"""Trigger and inspect both World 7-4 maze rewinds in the warpless replay."""

import argparse
from dataclasses import asdict, dataclass
import hashlib
import json
from pathlib import Path
import tempfile

from late_samples import MOVIE_DIGEST, check_steps
from prove_accel import PRG_DIGEST
from replay import read_movie, read_rom, replay


START = 55142
REFERENCE_END = START + 1600
# Frame indices use the post-frame snapshot convention after skipping two FM2 rows.
GROUPS = (
    (1, 55652, 55656, 55246, 6, 0x34, 0x0E),
    (2, 56080, 56084, 55656, 10, 0x66, 0x32),
)
A = 1 << 8


@dataclass(frozen=True)
class Frame:
    tick: int
    camera: int
    right: int
    column: int
    object_page: int
    object_cursor: int
    object_select: int
    enemy_page: int
    enemy_cursor: int
    enemy_select: int
    parser_task: int
    player_x: int
    player_y: int
    player_state: int
    loop_command: int
    correct: int
    passed: int
    mode: int
    task: int
    engine: int
    player_high_y: int

    @classmethod
    def read(cls, tick, ram):
        return cls(tick, 256 * ram[0x071A] + ram[0x071C],
                   256 * ram[0x071B] + ram[0x071D],
                   16 * ram[0x0725] + ram[0x0726],
                   ram[0x072A], ram[0x072C], ram[0x072B],
                   ram[0x073A], ram[0x0739], ram[0x073B], ram[0x071F],
                   256 * ram[0x006D] + ram[0x0086], ram[0x00CE], ram[0x001D],
                   ram[0x0745], ram[0x06D9], ram[0x06DA],
                   ram[0x0770], ram[0x0772], ram[0x000E], ram[0x00B5])


def verify(condition, message, *detail):
    if not condition:
        raise ValueError((message, *detail))


def check_rewind(before, after, group):
    _, _, tick, _, page, original, restored = group
    verify(after.tick == before.tick + 1 == tick, "unexpected rewind tick", before, after)
    verify(before.column == 16 * page and after.column == 16 * (page - 4),
           "render cursor did not rewind four pages", before, after)
    verify(before.object_page == page and after.object_page == page - 4
           and before.object_cursor == original and after.object_cursor == restored,
           "object cursor did not rewind to its ROM table entry", before, after)
    scroll = after.camera + 1024 - before.camera
    verify(0 <= scroll <= 3 and after.right - before.right == after.camera - before.camera,
           "camera boundaries displaced inconsistently", before, after)
    verify((before.correct, before.passed) == (2, 2) and before.loop_command != 0
           and (after.correct, after.passed, after.loop_command) == (0, 0, 0),
           "maze counters did not reset", before, after)
    verify(after.object_select == 0, "object page-select flag did not reset", after)
    # Enemy parsing can resume inside the same frame and advance past its reset.
    # Report the sampled cursor rather than expecting to see the transient zero.


def observe(core, path, rom, inputs, rows):
    fraction = extra = 0
    previous = None
    rewinds = []
    checkpoints = []
    outcome = None

    def capture(tick, ram):
        nonlocal previous, outcome, fraction, extra
        if tick < START:
            return
        frame = Frame.read(tick, ram)
        if previous:
            extra += max(0, 256 * (frame.camera - previous.camera) + ram[0x400] - fraction - 640)
        fraction = ram[0x400]
        rows.append(f"{tick - START} {frame.camera} {ram[0x73D]} {frame.column} "
                    f"{frame.parser_task} {fraction} {extra}")
        if tick == START:
            verify((ram[0x075F], ram[0x075C], ram[0x0750], frame.mode, frame.task, frame.engine)
                   == (6, 3, 0x64, 1, 3, 8), "incorrect replay alignment", frame)
        elif frame.passed != previous.passed:
            checkpoints.append([frame.tick, frame.column, frame.correct, frame.passed])
        if previous and frame.camera < previous.camera - 1000:
            rewinds.append((previous, frame))
        if frame.mode == 2:
            outcome = ("axe", frame.tick)
        elif frame.player_high_y >= 2 or frame.engine in (6, 11):
            outcome = ("death", frame.tick)
        elif frame.mode != 1 or frame.task != 3:
            outcome = ("interrupted", frame.tick)
        previous = frame

    for _ in replay(core, path, rom, inputs, after_frame=capture):
        if outcome:
            break
    return rewinds, checkpoints, outcome or ("timeout", len(inputs))


def report(name, result, edit=None):
    rewinds, checkpoints, outcome = result
    print(json.dumps({
        "sample": name, "edit": edit, "outcome": outcome, "checkpoints": checkpoints,
        "rewinds": [{"before": asdict(before), "after": asdict(after)} for before, after in rewinds],
    }), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("core", type=Path)
    parser.add_argument("warpless", type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    if hashlib.sha256(rom[16:32784]).hexdigest() != PRG_DIGEST:
        parser.error("expected the World NTSC PRG")
    if hashlib.sha256(args.warpless.read_bytes()).hexdigest() != MOVIE_DIGEST:
        parser.error("expected TASVideos movie 3728M")
    pads = read_movie(args.warpless, rom)[2:]
    with tempfile.TemporaryDirectory(prefix="smb-maze-samples-") as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        rows = []
        baseline = observe(args.core, path, rom, pads[:REFERENCE_END], rows)
        report("negative control: reference inputs", baseline)
        verify(not baseline[0] and baseline[2][0] == "axe"
               and [(col, correct, passed) for _, col, correct, passed in baseline[1]]
               == [(64, 1, 1), (80, 2, 2), (96, 0, 0),
                   (128, 1, 1), (144, 2, 2), (160, 0, 0)],
               "reference did not pass both mazes", baseline)
        for group in GROUPS:
            number, cut, rewind, splice, *_ = group
            jump = [(left | A, right) for left, right in pads[cut:cut + 3]]
            prefix = pads[:cut] + jump + pads[cut + 3:rewind]
            for name, source in (("unchanged continuation", rewind), ("retry splice", splice)):
                inputs = prefix + pads[source:source + 2000]
                result = observe(args.core, path, rom, inputs, rows)
                report(f"positive control: maze {number}, {name}", result,
                       {"add_A_after": cut, "ticks": 3, "resume_from": source})
                verify(bool(result[0]), "expected a rewind", number, name, result)
                check_rewind(*result[0][0], group)
        trace = Path(directory) / "snapshots.txt"
        trace.write_text("\n".join(rows) + "\n")
        count = 1 + 2 * len(GROUPS)
        print(json.dumps({"projection": check_steps(trace, count, len(rows) - count)}))


if __name__ == "__main__":
    main()
