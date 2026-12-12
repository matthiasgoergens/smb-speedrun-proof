# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check checkpoint selection in the original NTSC PRG."""

import argparse
import hashlib
from pathlib import Path

from py65.devices.mpu6502 import MPU

from replay import read_rom


PRG_DIGEST = "5374abb64cfb9b5d961856c60166cedc55859164cf2b8867730e144fa2bdd594"
ENTRY, END = 0x91E9, 0x9212
WORLD, LEVEL, CAMERA, HALFWAY = 0x075F, 0x075C, 0x071A, 0x075B
CHECKPOINTS = (
    (5, 6, 4, 0),
    (6, 5, 7, 0),
    (6, 6, 4, 0),
    (6, 6, 4, 0),
    (6, 6, 4, 0),
    (6, 6, 6, 0),
    (6, 5, 7, 0),
    (0, 0, 0, 0),
)


def checkpoint(cpu, world, level, camera):
    memory = cpu.memory
    memory[WORLD], memory[LEVEL], memory[CAMERA], memory[HALFWAY] = world, level, camera, 0xFF
    cpu.pc, cpu.p = ENTRY, cpu.UNUSED
    for _ in range(24):
        if cpu.pc == END:
            break
        cpu.step()
    else:
        raise ValueError(f"checkpoint code did not reach ${END:04x} (PC=${cpu.pc:04x})")
    threshold = CHECKPOINTS[world][level]
    expected = threshold if camera >= threshold else 0
    if memory[HALFWAY] != expected:
        raise ValueError(f"{world + 1}-{level + 1} camera={camera}: "
                         f"got {memory[HALFWAY]}, expected {expected}")


def negative_control(cpu):
    # Treat equality like a failed checkpoint check by bypassing the BEQ.
    address = 0x9209
    checkpoint(cpu, 0, 1, 6)
    original = cpu.memory[address]
    cpu.memory[address] = 0xD0
    try:
        checkpoint(cpu, 0, 1, 6)
    except ValueError as error:
        print(f"mutation detected (checkpoint equality): {error}")
    else:
        raise ValueError("checkpoint equality mutation was not detected")
    finally:
        cpu.memory[address] = original


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path, help="local NTSC .nes image or ZIP")
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected the World NTSC PRG")
    cpu = MPU(memory=[0] * 0x8000 + list(prg))
    for world in range(8):
        for level in range(4):
            for camera in range(256):
                checkpoint(cpu, world, level, camera)
    print("checked all 8192 WorldNumber, LevelNumber and camera-page combinations")
    negative_control(cpu)


if __name__ == "__main__":
    main()
