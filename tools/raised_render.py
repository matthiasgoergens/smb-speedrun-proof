"""Generate private cartridge slices and candidate parser states for Lean."""

from py65.devices.mpu6502 import MPU

from check_raised_draw import call


RANGES = (
    (0x8e04, 0x8e19), (0x92db, 0x92f7), (0x93ad, 0x96f2),
    (0x98dd, 0x9957), (0x9a25, 0x9a50), (0x9b0e, 0x9b3d),
    (0x9b7d, 0x9bf6), (0xa3fc, 0xa46b), (0xbde8, 0xbdf8),
    (0xc68a, 0xc692), (0xc787, 0xc7a0), (0xc7db, 0xc7df),
)
FIELDS = (0x6a0, *range(0x725, 0x733), 0x741, 0x742, 0x743, 0x745)
CELLS = (0x637, 0x647, 0x618, 0x628, 0x638, 0x648, 0x617, 0x627)


def program(prg, ranges=RANGES):
    parts = []
    for lo, hi in ranges:
        chunk = prg[lo-0x8000:hi-0x8000]
        if len(chunk) != hi-lo:
            raise ValueError("truncated program")
        value = int.from_bytes(chunk, "little")
        parts.append(f"  if {lo} ≤ pc ∧ pc < {hi} then ({value} >>> (8*(pc-{lo})))%256 else")
    return "\n".join(parts)


def snapshots(prg):
    """Supply witnesses only. Lean replays each step with the extracted code."""
    cpu = MPU()
    ram = cpu.memory
    ram[0x8000:] = prg[:0x8000]
    cursor = [16, 7, 0, 6, 7, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 3, 0, 0, 0]
    cells = [0]*len(CELLS)
    for col in range(112, 153):
        ram[:2048] = [0]*2048
        for addr, value in zip(FIELDS, cursor, strict=True):
            ram[addr] = value
        ram[0xe7:0xe9] = [252, 163]
        ram[0x74e], ram[0x75f], ram[0x760] = 3, 7, 3
        call(cpu, 0x93fc, [0]*4)
        call(cpu, 0x92db, [0]*4)
        cursor = [ram[i] for i in FIELDS]
        cells = [ram[i]+1 if i%16 == col%16 and col//16%2 else old
                 for i, old in zip(CELLS, cells, strict=True)]
        yield cursor, cells


def certificate(prg):
    lines = [
        "private theorem prefix0 (slots : Nat → Fin 6) :",
        "    journey code slots 0 = some start := rfl",
    ]
    for i, (cursor, cells) in enumerate(snapshots(prg), 1):
        lines.extend([
            f"private theorem prefix{i} (slots : Nat → Fin 6) :",
            f"    journey code slots {i} = some ({cursor},{cells}) := by",
            f"  apply Render.next (prefix{i-1} slots)",
        ])
        if 111+i not in (115, 122, 132, 142, 152):
            lines.extend([
                "  intro slot",
                f"  simp only [show plant (112+{i-1}) = false by decide, Bool.false_eq_true, ↓reduceIte]",
            ])
        lines.append("  decide +kernel")
    return "\n".join(lines)
