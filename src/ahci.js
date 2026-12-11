/*
 * Minimal AHCI HBA for v86.
 *
 * Implements one SATA port, ATA DMA/IDENTIFY and the ATAPI packet commands
 * needed for optical-media discovery and reads. DMA is restricted to guest
 * physical addresses representable by the current v86 memory API.
 */

const AHCI_MMIO_BASE = 0xFEC10000;
const AHCI_MMIO_SIZE = 0x2000;
const AHCI_PCI_ID = 0x1C << 3;

const HBA_GHC_HR = 1;
const HBA_GHC_IE = 1 << 1;
const HBA_GHC_AE = 1 << 31;

const PXIS_DHRS = 1;
const PXIS_PCS = 1 << 6;
const PXIS_TFES = 1 << 30;

const PXCMD_ST = 1;
const PXCMD_FRE = 1 << 4;
const PXCMD_FR = 1 << 14;
const PXCMD_CR = 1 << 15;

const FIS_TYPE_REG_H2D = 0x27;
const ATA_IDENTIFY = 0xEC;
const ATA_IDENTIFY_PACKET = 0xA1;
const ATA_READ_DMA = 0xC8;
const ATA_READ_DMA_EXT = 0x25;
const ATA_WRITE_DMA = 0xCA;
const ATA_WRITE_DMA_EXT = 0x35;
const ATA_FLUSH_CACHE = 0xE7;
const ATA_FLUSH_CACHE_EXT = 0xEA;
const ATA_PACKET = 0xA0;

function read_u16(bytes, offset)
{
    return bytes[offset] | bytes[offset + 1] << 8;
}

function read_u32_bytes(bytes, offset)
{
    return (bytes[offset] | bytes[offset + 1] << 8 |
        bytes[offset + 2] << 16 | bytes[offset + 3] << 24) >>> 0;
}

function read_u64_number(bytes, offset)
{
    const low = read_u32_bytes(bytes, offset);
    const high = read_u32_bytes(bytes, offset + 4);
    return high * 0x100000000 + low;
}

function set_word(view, word, value)
{
    view.setUint16(word * 2, value, true);
}

function make_identify(is_atapi, sectors)
{
    const data = new Uint8Array(512);
    const view = new DataView(data.buffer);
    set_word(view, 0, is_atapi ? 0x8580 : 0x0040);
    set_word(view, 1, Math.min(16383, Math.ceil(sectors / 255 / 63)));
    set_word(view, 3, 16);
    set_word(view, 6, 63);

    const put_string = (first_word, word_count, value) =>
    {
        value = value.padEnd(word_count * 2, " ").slice(0, word_count * 2);
        for(let i = 0; i < value.length; i += 2)
        {
            data[(first_word + i / 2) * 2] = value.charCodeAt(i + 1);
            data[(first_word + i / 2) * 2 + 1] = value.charCodeAt(i);
        }
    };

    put_string(10, 10, "V86AHCI0000000000001");
    put_string(23, 4, "1.0");
    put_string(27, 20, is_atapi ? "V86 SATA ATAPI CD-ROM" : "V86 SATA DISK");
    set_word(view, 47, 0x8001);
    set_word(view, 49, 1 << 9 | 1 << 8);
    set_word(view, 53, 7);
    set_word(view, 60, Math.min(sectors, 0x0FFFFFFF));
    set_word(view, 61, Math.floor(Math.min(sectors, 0x0FFFFFFF) / 0x10000));
    set_word(view, 83, 1 << 10 | 1 << 12);
    set_word(view, 86, 1 << 10 | 1 << 12);
    set_word(view, 100, sectors & 0xFFFF);
    set_word(view, 101, Math.floor(sectors / 0x10000) & 0xFFFF);
    set_word(view, 102, Math.floor(sectors / 0x100000000) & 0xFFFF);
    set_word(view, 103, 0);
    return data;
}

/**
 * @constructor
 * @param {*} cpu
 * @param {*} disk_buffer
 * @param {*} cdrom_buffer
 */
export function AHCIController(cpu, disk_buffer, cdrom_buffer)
{
    this.cpu = cpu;
    this.pci = cpu.devices.pci;
    this.irq_asserted = false;
    this.disk_buffer = disk_buffer || null;
    this.cdrom_buffer = cdrom_buffer || null;
    this.buffer = this.cdrom_buffer; // Preserve the optical-drive manager API.
    this.disk_sector_size = 512;
    this.cdrom_sector_size = 2048;

    this.host = new Uint32Array(64);
    this.port = new Uint32Array(64);
    this.pending = new Set();

    this.host[0] = 0x00301F01; // 32 command slots, 3 Gbit/s, two ports
    this.host[3] = 3;          // Ports 0 and 1 implemented
    this.host[4] = 0x00010300; // AHCI 1.3
    this.init_port(0, this.disk_buffer, false);
    this.init_port(1, this.cdrom_buffer, true);

    this.name = "ahci";
    this.pci_id = AHCI_PCI_ID;
    const pci = new Uint8Array(256);
    pci[0] = 0x86; pci[1] = 0x80; // Intel
    pci[2] = 0x22; pci[3] = 0x29; // ICH9 AHCI
    pci[4] = 0x06; pci[5] = 0x00; // memory + bus master
    pci[6] = 0x10; pci[7] = 0x02;
    pci[8] = 0x02;               // revision
    pci[9] = 0x01;               // SATA AHCI programming interface
    pci[10] = 0x06;              // SATA controller
    pci[11] = 0x01;              // mass storage
    pci[14] = 0x00;
    pci[0x24] = AHCI_MMIO_BASE & 0xFF;
    pci[0x25] = AHCI_MMIO_BASE >>> 8 & 0xFF;
    pci[0x26] = AHCI_MMIO_BASE >>> 16 & 0xFF;
    pci[0x27] = AHCI_MMIO_BASE >>> 24 & 0xFF;
    pci[0x3C] = 0; // PCI core routes INTx from the device slot and pin.
    pci[0x3D] = 1;
    this.pci_space = Array.from(pci);
    this.pci_bars = [undefined, undefined, undefined, undefined, undefined, { size: AHCI_MMIO_SIZE }];

    cpu.devices.pci.register_device(this);

    cpu.io.mmap_register(AHCI_MMIO_BASE, AHCI_MMIO_SIZE,
        addr => this.mmio_read8((addr >>> 0) - AHCI_MMIO_BASE),
        (addr, value) => this.mmio_write8((addr >>> 0) - AHCI_MMIO_BASE, value),
        addr => this.mmio_read32((addr >>> 0) - AHCI_MMIO_BASE),
        (addr, value) => this.mmio_write32((addr >>> 0) - AHCI_MMIO_BASE, value));
}

AHCIController.prototype.mmio_read8 = function(offset)
{
    const value = this.mmio_read32(offset & ~3);
    return value >>> ((offset & 3) * 8) & 0xFF;
};

AHCIController.prototype.mmio_write8 = function(offset, value)
{
    const aligned = offset & ~3;
    const shift = (offset & 3) * 8;
    const old = this.mmio_read32(aligned);
    this.mmio_write32(aligned, (old & ~(0xFF << shift) | (value & 0xFF) << shift) >>> 0);
};

AHCIController.prototype.init_port = function(port_index, buffer, is_atapi)
{
    const base = port_index * 32;
    this.port[base + 8] = 0x50;
    this.port[base + 9] = buffer ? (is_atapi ? 0xEB140101 : 0x00000101) : 0xFFFFFFFF;
    this.port[base + 10] = buffer ? 0x123 : 0;
};

AHCIController.prototype.mmio_read32 = function(offset)
{
    offset &= ~3;
    if(offset < 0x100)
    {
        return this.host[offset >>> 2] >>> 0;
    }
    if(offset >= 0x100 && offset < 0x200)
    {
        return this.port[(offset - 0x100) >>> 2] >>> 0;
    }
    return 0;
};

AHCIController.prototype.mmio_write32 = function(offset, value)
{
    offset &= ~3;
    value >>>= 0;

    if(offset < 0x100)
    {
        const index = offset >>> 2;
        if(index === 1)
        {
            if(value & HBA_GHC_HR)
            {
                this.host.fill(0);
                this.host[0] = 0x00301F01;
                this.host[3] = 3;
                this.host[4] = 0x00010300;
                this.port.fill(0);
                this.pending.clear();
                this.init_port(0, this.disk_buffer, false);
                this.init_port(1, this.cdrom_buffer, true);
                this.host[1] = HBA_GHC_AE;
                this.update_irq();
                return;
            }
            this.host[1] = value & (HBA_GHC_AE | HBA_GHC_IE);
            this.update_irq();
        }
        else if(index === 2)
        {
            this.host[2] &= ~value;
            this.update_irq();
        }
        return;
    }

    if(offset < 0x200)
    {
        const port_index = (offset - 0x100) >>> 7;
        const index = ((offset - 0x100) & 0x7F) >>> 2;
        const port = this.port.subarray(port_index * 32, port_index * 32 + 32);
        if(index === 4 || index === 12 || index === 13)
        {
            port[index] &= ~value; // PxIS, PxSERR, PxSACT are W1C
            if(index === 4) this.update_irq();
        }
        else if(index === 6)
        {
            port[index] = value & ~(PXCMD_CR | PXCMD_FR);
            if(value & PXCMD_ST) port[index] |= PXCMD_CR;
            if(value & PXCMD_FRE) port[index] |= PXCMD_FR;
        }
        else if(index === 14)
        {
            port[index] |= value;
            this.process_commands(port_index, value);
        }
        else
        {
            port[index] = value;
            if(index === 5) this.update_irq(); // PxIE
        }
    }
};

AHCIController.prototype.raise_interrupt = function(port_index, port_is)
{
    const port = this.port.subarray(port_index * 32, port_index * 32 + 32);
    port[4] |= port_is;
    this.host[2] |= 1 << port_index;
    this.update_irq();
};

AHCIController.prototype.update_irq = function()
{
    let active = false;
    if(this.host[1] & HBA_GHC_IE)
    {
        for(let port_index = 0; port_index < 2; port_index++)
        {
            const port = this.port.subarray(port_index * 32, port_index * 32 + 32);
            if((this.host[2] & (1 << port_index)) && (port[4] & port[5]))
            {
                active = true;
                break;
            }
        }
    }
    if(active && !this.irq_asserted)
    {
        this.pci.raise_irq(this.pci_id);
        this.irq_asserted = true;
    }
    else if(!active && this.irq_asserted)
    {
        this.pci.lower_irq(this.pci_id);
        this.irq_asserted = false;
    }
};

AHCIController.prototype.process_commands = function(port_index, mask)
{
    const port = this.port.subarray(port_index * 32, port_index * 32 + 32);
    if(!(this.host[1] & HBA_GHC_AE) || !(port[6] & PXCMD_ST))
    {
        return;
    }

    for(let slot = 0; slot < 32; slot++)
    {
        const pending_id = port_index * 32 + slot;
        if(!(mask & (1 << slot)) || this.pending.has(pending_id))
        {
            continue;
        }
        this.pending.add(pending_id);
        this.execute_command(slot, port_index);
    }
};

AHCIController.prototype.execute_command = function(slot, port_index)
{
    const port = this.port.subarray(port_index * 32, port_index * 32 + 32);
    const clb = port[0] >>> 0;
    const clbu = port[1] >>> 0;
    if(clbu || !clb)
    {
        this.finish_command(slot, true, 0, port_index);
        return;
    }

    const header_addr = clb + slot * 32;
    const header = this.cpu.read_blob(header_addr, 32);
    const flags = read_u16(header, 0);
    const prdtl = read_u16(header, 2);
    const table_addr = read_u32_bytes(header, 8);
    const table_high = read_u32_bytes(header, 12);
    if(table_high || !table_addr || prdtl > 256)
    {
        this.finish_command(slot, true, 0, port_index);
        return;
    }

    const table = this.cpu.read_blob(table_addr, 0x80 + prdtl * 16);
    const fis = table.subarray(0, 20);
    if(fis[0] !== FIS_TYPE_REG_H2D)
    {
        this.finish_command(slot, true, 0, port_index);
        return;
    }

    const command = fis[2];
    const is_atapi = !!(flags & 1 << 5);
    const descriptors = [];
    let total = 0;

    for(let i = 0; i < prdtl; i++)
    {
        const offset = 0x80 + i * 16;
        const address = read_u64_number(table, offset);
        const length = (read_u32_bytes(table, offset + 12) & 0x3FFFFF) + 1;
        if(address > 0xFFFFFFFF || address + length > 0x100000000 || total + length > 64 * 1024 * 1024)
        {
            this.finish_command(slot, true, 0, port_index);
            return;
        }
        descriptors.push({ address, length });
        total += length;
    }

    const complete = (error, transferred) =>
    {
        const header_done = this.cpu.read_blob(header_addr, 32).slice();
        const view = new DataView(header_done.buffer, header_done.byteOffset, header_done.byteLength);
        view.setUint32(4, transferred >>> 0, true);
        this.cpu.write_blob(header_done, header_addr);
        this.finish_command(slot, error, transferred, port_index);
    };

    const dma_to_guest = data =>
    {
        let offset = 0;
        for(const descriptor of descriptors)
        {
            const count = Math.min(descriptor.length, data.length - offset);
            if(count <= 0) break;
            this.cpu.write_blob(data.subarray(offset, offset + count), descriptor.address);
            offset += count;
        }
        complete(offset !== data.length, offset);
    };

    const dma_from_guest = (length, callback) =>
    {
        const data = new Uint8Array(length);
        let offset = 0;
        for(const descriptor of descriptors)
        {
            const count = Math.min(descriptor.length, length - offset);
            if(count <= 0) break;
            data.set(this.cpu.read_blob(descriptor.address, count), offset);
            offset += count;
        }
        callback(data);
    };

    if(command === ATA_IDENTIFY || command === ATA_IDENTIFY_PACKET)
    {
        const buffer = port_index === 1 || command === ATA_IDENTIFY_PACKET ? this.cdrom_buffer : this.disk_buffer;
        if(!buffer)
        {
            complete(true, 0);
            return;
        }
        const sector_size = command === ATA_IDENTIFY_PACKET ? this.cdrom_sector_size : this.disk_sector_size;
        dma_to_guest(make_identify(command === ATA_IDENTIFY_PACKET, Math.floor(buffer.byteLength / sector_size)));
        return;
    }

    if(command === ATA_PACKET && is_atapi && port_index === 1 && this.cdrom_buffer)
    {
        const packet = table.subarray(0x40, 0x50);
        this.execute_packet(packet, descriptors, complete, dma_to_guest);
        return;
    }

    const buffer = this.disk_buffer;
    if(command === ATA_FLUSH_CACHE || command === ATA_FLUSH_CACHE_EXT)
    {
        complete(false, 0);
        return;
    }
    if(port_index !== 0 || !buffer || (command !== ATA_READ_DMA && command !== ATA_READ_DMA_EXT &&
        command !== ATA_WRITE_DMA && command !== ATA_WRITE_DMA_EXT))
    {
        complete(true, 0);
        return;
    }

    const lba = fis[4] + fis[5] * 0x100 + fis[6] * 0x10000 +
        fis[8] * 0x1000000 + fis[9] * 0x100000000 + fis[10] * 0x10000000000;
    const is_lba48 = command === ATA_READ_DMA_EXT || command === ATA_WRITE_DMA_EXT;
    const count_register = is_lba48 ? fis[12] | fis[13] << 8 : fis[12];
    const count = count_register || (is_lba48 ? 65536 : 256);
    const byte_count = count * this.disk_sector_size;
    const start = lba * this.disk_sector_size;

    if(!Number.isSafeInteger(start) || start + byte_count > buffer.byteLength ||
        byte_count > total)
    {
        complete(true, 0);
        return;
    }

    if(command === ATA_READ_DMA || command === ATA_READ_DMA_EXT)
    {
        buffer.get(start, byte_count, data =>
        {
            dma_to_guest(new Uint8Array(data.buffer || data, data.byteOffset || 0, data.byteLength || data.length));
        });
    }
    else
    {
        dma_from_guest(byte_count, data =>
        {
            buffer.set(start, data, () => complete(false, data.length));
        });
    }
};

AHCIController.prototype.execute_packet = function(packet, descriptors, complete, dma_to_guest)
{
    const opcode = packet[0];
    const buffer = this.cdrom_buffer;
    let response;

    if(opcode === 0x00) // TEST UNIT READY
    {
        complete(false, 0);
        return;
    }
    else if(opcode === 0x03) // REQUEST SENSE
    {
        response = new Uint8Array(18);
        response[0] = 0x70;
        response[7] = 10;
    }
    else if(opcode === 0x12) // INQUIRY
    {
        response = new Uint8Array(36);
        response[0] = 5;
        response[1] = 0x80;
        response[4] = 31;
        response.set(new TextEncoder().encode("V86     "), 8);
        response.set(new TextEncoder().encode("SATA CD-ROM     "), 16);
        response.set(new TextEncoder().encode("1.0 "), 32);
    }
    else if(opcode === 0x1A) // MODE SENSE(6)
    {
        response = new Uint8Array([3, 0, 0x80, 0]);
    }
    else if(opcode === 0x5A) // MODE SENSE(10)
    {
        response = new Uint8Array(8);
        response[1] = 6;
        response[3] = 0x80;
    }
    else if(opcode === 0x43) // READ TOC, format 0
    {
        response = new Uint8Array(20);
        const view = new DataView(response.buffer);
        view.setUint16(0, 18, false);
        response[2] = 1;
        response[3] = 1;
        response[5] = 0x14;
        response[6] = 1;
        const last_lba = Math.max(0, Math.floor(buffer.byteLength / this.cdrom_sector_size) - 1);
        response[13] = 0x14;
        response[14] = 0xAA;
        view.setUint32(16, last_lba >>> 0, false);
    }
    else if(opcode === 0x1B || opcode === 0x1E) // START STOP / PREVENT ALLOW
    {
        complete(false, 0);
        return;
    }
    else if(opcode === 0x25) // READ CAPACITY
    {
        response = new Uint8Array(8);
        const last_lba = Math.max(0, Math.floor(buffer.byteLength / this.cdrom_sector_size) - 1);
        const view = new DataView(response.buffer);
        view.setUint32(0, last_lba >>> 0, false);
        view.setUint32(4, this.cdrom_sector_size, false);
    }
    else if(opcode === 0x28) // READ(10)
    {
        const lba = packet[2] * 0x1000000 + packet[3] * 0x10000 + packet[4] * 0x100 + packet[5];
        const count = packet[7] * 256 + packet[8];
        const start = lba * this.cdrom_sector_size;
        const length = count * this.cdrom_sector_size;
        if(start + length > buffer.byteLength || length > descriptors.reduce((a, d) => a + d.length, 0))
        {
            complete(true, 0);
            return;
        }
        buffer.get(start, length, data =>
        {
            dma_to_guest(new Uint8Array(data.buffer || data, data.byteOffset || 0, data.byteLength || data.length));
        });
        return;
    }
    else
    {
        complete(true, 0);
        return;
    }

    const capacity = descriptors.reduce((a, d) => a + d.length, 0);
    dma_to_guest(response.subarray(0, Math.min(response.length, capacity)));
};

AHCIController.prototype.finish_command = function(slot, error, transferred, port_index)
{
    this.pending.delete(port_index * 32 + slot);
    const port = this.port.subarray(port_index * 32, port_index * 32 + 32);
    port[14] &= ~(1 << slot);
    port[8] = error ? 0x51 : 0x50;

    const fb = port[2] >>> 0;
    const fbu = port[3] >>> 0;
    if(fb && !fbu)
    {
        const fis = new Uint8Array(20);
        fis[0] = 0x34; // Register D2H FIS
        fis[1] = 0x40;
        fis[2] = error ? 0x51 : 0x50;
        fis[3] = error ? 0x04 : 0;
        fis[4] = 0;
        this.cpu.write_blob(fis, fb + 0x40);
    }

    this.raise_interrupt(port_index, error ? PXIS_TFES : PXIS_DHRS);
};

AHCIController.prototype.set_cdrom = function(buffer)
{
    this.cdrom_buffer = buffer || null;
    this.buffer = this.cdrom_buffer;
    this.init_port(1, this.cdrom_buffer, true);
    this.raise_interrupt(1, PXIS_PCS);
};

AHCIController.prototype.has_disk = function()
{
    return !!this.cdrom_buffer;
};

AHCIController.prototype.eject = function()
{
    this.set_cdrom(null);
};

AHCIController.prototype.get_state = function()
{
    return {
        host: Array.from(this.host),
        port: Array.from(this.port),
    };
};

AHCIController.prototype.set_state = function(state)
{
    if(!state) return;
    this.host.set(state.host);
    this.port.set(state.port);
    this.pending.clear();
    this.update_irq();
};
