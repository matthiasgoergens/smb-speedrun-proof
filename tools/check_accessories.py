"""Compare FCEUmm replay RAM with active Four Score pads or a Zapper."""

import argparse
from pathlib import Path
import random
import tempfile

from check_clock import sample_pads
from replay import RAM_FIELDS, read_movie, read_rom, replay

# FCEUmm's libretro device subclasses.
GAMEPAD = (2 << 8) | 1
ZAPPER = (1 << 8) | 2
LIGHTGUN = 4


def gun_input(frame, port, device, index, button):
    if (port, device, index) != (1, LIGHTGUN, 0):
        return 0
    if button == 2:  # Trigger.
        return (frame // 8) % 2
    if button in (13, 14):  # Aim over the visible screen.
        return 1800 * (frame % 31) - 27000
    return 0


def control_rom():
    # Strobe, read each port nine times and record each ninth byte.
    # Repeat outside the game to check that the accessory setup affects I/O.
    program = bytes.fromhex(
        "a9 01 8d 16 40 a9 00 8d 16 40 a2 09 ad 16 40 ca d0 fa "
        "8d 70 07 a2 09 ad 17 40 ca d0 fa 8d 72 07 4c 00 80"
    )
    prg = bytearray(16 * 1024)
    prg[:len(program)] = program
    prg[-6:] = b"\x00\x80" * 3
    return b"NES\x1a\x01\x00" + bytes(10) + prg


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, required=True)
    parser.add_argument("--rom", type=Path, required=True)
    parser.add_argument("--movie", type=Path, required=True)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    movie = read_movie(args.movie, rom, "PAL")
    if any(port2 for _, port2 in movie):
        parser.error("the test expects the published PAL movie with neutral port 2")
    four_score = ((2, GAMEPAD), (3, GAMEPAD))
    gun = ((1, ZAPPER),)
    with tempfile.TemporaryDirectory(prefix="smb-accessory-") as temp:
        path = Path(temp) / "game.nes"
        fixture = control_rom()
        path.write_bytes(fixture)
        mode = tuple(RAM_FIELDS).index("mode")
        task = tuple(RAM_FIELDS).index("mode_task")
        neutral = [(0, 0, 0, 0)] * 48
        extra_a = [(0, 0, 1 << 8, 1 << 8)] * 48
        default_control = list(replay(args.core, path, fixture, extra_a, "PAL"))
        score_control = list(replay(args.core, path, fixture, extra_a, "PAL", devices=four_score))
        score_neutral = list(replay(args.core, path, fixture, neutral, "PAL", devices=four_score))
        zapper_control = list(replay(
            args.core, path, fixture, neutral, "PAL", devices=gun, peripheral_input=gun_input
        ))
        # Ignore power-on rows, where the fixture is still starting.
        control_bits = [tuple(sorted({(row[mode] & 1, row[task] & 1) for row in control[8:]}))
                        for control in (default_control, score_control, score_neutral)]
        trigger_bits = tuple(sorted({(row[task] >> 4) & 1 for row in zapper_control[8:]}))
        if control_bits != [((1, 1),), ((1, 1),), ((0, 0),)] or trigger_bits != (0, 1):
            parser.exit(1, f"accessory positive control failed: {control_bits}, {trigger_bits}\n")
        print("ninth read (default, Four Score A, Four Score neutral):", control_bits)
        print("Zapper trigger states:", trigger_bits)

        path.write_bytes(rom)
        for source, inputs in (
            ("published", movie),
            ("generated from power-on", [(0, 0)] * 60 + [(1 << 3, 0)] + sample_pads(65, 900)),
        ):
            baseline = list(replay(args.core, path, rom, inputs, "PAL"))
            control_frames = sum(row[mode] == 1 and row[task] == 3 for row in baseline)
            if not control_frames:
                parser.exit(1, f"{source}: no game-engine frames\n")
            rng = random.Random(64)
            extra_pads = [(p1, p2, rng.randrange(512) & ~2, rng.randrange(512) & ~2)
                          for p1, p2 in inputs]
            for name, frames, devices, input_source in (
                ("Four Score", extra_pads, four_score, None),
                ("Zapper", inputs, gun, gun_input),
            ):
                actual = list(replay(args.core, path, rom, frames, "PAL", devices=devices,
                                     peripheral_input=input_source))
                if actual != baseline:
                    frame = next((i for i, (a, b) in enumerate(zip(actual, baseline), 1) if a != b),
                                 min(len(actual), len(baseline)) + 1)
                    parser.exit(1, f"{source}: {name} changed sampled RAM at frame {frame}\n")
                print(f"{source}: {name}, {len(actual)} rows identical, {control_frames} in game")


if __name__ == "__main__":
    main()
