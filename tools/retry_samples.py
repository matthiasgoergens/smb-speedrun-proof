"""Check three NTSC deaths through the first return to control.

Stop at the first restart or fail after 5000 frames. Test the
post-playfield fall and the reload separately. The schedules
exercise different death types and phases, not independent draws.
"""

import argparse
from pathlib import Path
import tempfile

from replay import read_movie, read_rom, replay


def check(core, path, rom, movie, branch, mask, target):
    fall = reload_frame = last_y = None
    max_step = 0
    peak = camera = 0
    done = False

    def inputs():
        for f in range(1, 5001):
            if done:
                return
            if not branch:
                yield (8 if f == 34 else 129 if f > 194 else 0), 0
            elif f <= branch:
                yield movie[f-1]
            else:
                yield mask, 0

    def sample(f, r):
        nonlocal peak, camera, fall, last_y, reload_frame, done, max_step
        if f <= max(194, branch):
            return
        y = 256*r[0xb5] + r[0xce]
        if fall is None:
            peak = max(peak, 256*r[0x6d] + r[0x86])
        if fall is None and 512 <= y < 768:
            fall = f
            camera = r[0x71a]
            if peak < 256*camera:
                raise ValueError(("unearned progress", peak, camera))
            if y > 517:
                raise ValueError(("first fall position", f, y))
        if fall is None:
            return
        if reload_frame is None:
            if r[0x772] != 0 and r[0x71a] != camera:
                raise ValueError(("camera moved during fall", f, camera, r[0x71a]))
            if r[0xe] == 6:
                if y < 1024 or f-fall < 102:
                    raise ValueError(("early life loss", f, y, fall))
            if r[0x772] == 0:
                reload_frame = f
                if r[0x75b] != target or last_y < 1024:
                    raise ValueError(("reload", f, last_y, r[0x75b]))
            elif last_y is not None and last_y < 1024:
                max_step = max(max_step, y-last_y)
                if max_step > 5:
                    raise ValueError(("fall speed", f, last_y, y))
            last_y = y
        elif r[0x772] == 3 and r[0xe] == 8:
            x = 256*r[0x6d] + r[0x86]
            print(branch, mask, peak, camera, fall, max_step, reload_frame, f, x)
            if x != target*256+40 or f-reload_frame < 127 or f-fall < 229:
                raise ValueError(("restart", f, x))
            done = True

    for _ in replay(core, path, rom, inputs(), after_frame=sample):
        pass
    if not done:
        raise ValueError(("missing restart", branch, fall, reload_frame))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    movie = read_movie(args.happy, rom)[2:]
    print("branch mask peak camera fall max_step reload control x")
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for schedule in [(0, 129, 0), (3188, 64, 6), (3308, 128, 6)]:
            check(args.core, path, rom, movie, *schedule)


if __name__ == "__main__":
    main()
