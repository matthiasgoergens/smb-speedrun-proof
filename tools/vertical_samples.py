"""Sample the 1-1 return from first control through the last possible deep push."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from itertools import islice
from pathlib import Path
import sys
import tempfile

from gravity_samples import Row
from hop_search import state_api
from replay import read_movie, read_rom, replay
from return_samples import generated, REFERENCES, HORIZON


def emit(name, tick, ram):
    row = Row.read(ram)
    if not row.valid:
        raise ValueError(f"{name}: left the small-player room on tick {tick}")
    x = (ram[0x6D]*256 + ram[0x86])*256 + ram[0x400]
    print(name, tick, x, row.y, row.velocity, ram[0x70A], row.state, row.engine)


def sample(core_path, path, rom, movie, label, root, endpoint):
    core = state_api(core_path)
    fresh = []
    ram = None

    def capture(frame, view):
        nonlocal ram
        ram = view

    inputs = movie[:root+HORIZON]
    for i, _ in enumerate(replay(core_path, path, rom, inputs, after_frame=capture), 1):
        if i >= root:
            fresh.append(bytes(ram))
    if len(fresh) != HORIZON+1 or Row.read(fresh[0]).y != 144*256:
        raise ValueError(f"{label}: return alignment failed")
    if Row.read(fresh[endpoint-root]).y != 161*256+40:
        raise ValueError(f"{label}: unexpected reference height")

    pending = deque(inputs[:root])

    def schedule():
        while pending:
            yield pending.popleft()

    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as stream:
        for _ in islice(stream, root):
            pass
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        if not size or bytes(ram) != fresh[0] or not core.retro_serialize(saved, size):
            raise ValueError(f"{label}: could not save return root")
        reference = [mask for mask, _ in inputs[root:]]
        counts = Counter()

        def branch(name, masks, check=False):
            if not core.retro_unserialize(saved, size) or bytes(ram) != fresh[0]:
                raise ValueError(f"{name}: restore failed")
            pending.extend((mask, 0) for mask in masks[:237])
            for tick in range(238):
                if tick:
                    next(stream)
                if check and bytes(ram) != fresh[tick]:
                    raise ValueError(f"{name}: calibration failed on tick {tick}")
                if name:
                    emit(name, tick, ram)
                if ram[14] != 8:
                    break
            pending.clear()
            if name:
                counts[ram[14]] += 1

        branch(f"{label}-reference", reference, True)
        for trial, masks in generated(reference):
            branch(f"{label}-{trial}", masks)
        branch(None, reference, True)
        print(label, dict(counts), file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happylee", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for label, root, endpoint in REFERENCES:
            movie = read_movie(getattr(args, label), rom)
            if any(left or right for left, right in movie[:2]):
                parser.error("expected two leading neutral rows")
            sample(args.core, path, rom, movie[2:], label, root, endpoint)


if __name__ == "__main__":
    main()
