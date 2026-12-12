# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Verify 8-4 transfer records and loop code, then exercise both loop branches."""

import argparse
import hashlib
from itertools import product
from pathlib import Path
import subprocess
import tempfile

from py65.devices.mpu6502 import MPU

import raised_render
from check_loop import reach
from prove_accel import PRG_DIGEST
from replay import read_movie, read_rom, replay
from check_warp import sample


def generate(prg):
    template = Path(__file__).with_name("castle-path.lean.in").read_text()
    renderer = Path(__file__).with_name("raised-render.lean.in").read_text()
    imports, body = renderer.split("\n\n", 1)
    template = imports + "\n" + template + "\n" + body
    template += Path(__file__).with_name("intro.lean.in").read_text()
    template += Path(__file__).with_name("random-clock.lean.in").read_text()
    template += Path(__file__).with_name("final-collision.lean.in").read_text()
    return template.format(
        columnCode=raised_render.program(prg), columnProof=raised_render.certificate(prg),
        landingSign=list(prg[0x5d22:0x5d26]),
        landingPad=list(prg[0x30e9:0x312e]), downGate=list(prg[0x5ee8:0x5efa]),
        feetStart=list(prg[0x5cf6:0x5d15]),
        sideDispatch=list(prg[0x5d76:0x5e03]), tileCheck=list(prg[0x5ebd:0x5ee8]),
        tileType=list(prg[0x5f96:0x5fb9]),
        wallStop=list(prg[0x5f4b:0x5f8b]),
        sideProbe=list(prg[0x63b0:0x6432]), sideAddr=list(prg[0x1bdd:0x1bf6]),
        gravInit=list(prg[0x1136:0x113b]), gravCopy=list(prg[0x336d:0x3376]),
        gravCall=list(prg[0x33ac:0x33c7]), gravHead=list(prg[0x3f4c:0x3f63]),
        gravSet=list(prg[0x3fad:0x3fb4]), gravLoop=list(prg[0x3fd7:0x4047]),
        entrance=list(prg[0x3069:0x309b]), ready=list(prg[0x30d3:0x30e9]),
        sideControl=list(prg[0x321f:0x3233]), reloadPipe=list(prg[0x5dd7:0x5e05]),
        menu=list(prg[0x245:0x258]), decrement=list(prg[0x100:0x119]),
        screenInit=list(prg[0x102a:0x102f]), screenEnd=list(prg[0x89d:0x8ae]),
        screenStep=list(prg[0x693:0x704]), screenInc=list(prg[0x745:0x752]),
        screenTable=list(prg[0x56d:0x58b]),
        random=list(prg[0x11b:0x138]), initialise=list(prg[0x34:0x3c]),
        ranges=list(prg[0x5061:0x5065]), selectRange=list(prg[0x50de:0x50ea]),
        boxes=list(prg[0x6325:0x6388]), buildBox=list(prg[0x629c:0x62de]),
        bounds=list(prg[0x61fd:0x6229]), body=list(prg[0x5853:0x58bb]),
        damage=list(prg[0x592c:0x5965]), screen=list(prg[0x5c41:0x5c62]),
        enemyTail=list(prg[0x41d5:0x426c]),
        table=list(prg[0x1cb4:0x1d70]),
        enemies=list(prg[0x1e1f:0x1e1f+58]), pool=list(prg[0x219b:0x219b+20]),
        leadCode=list(prg[0x2fa2:0x2fa9]),
        objects=list(prg[0x23fc:0x23fc+111]), wet=list(prg[0x2ec2:0x2ec2+25]),
        decode=list(prg[0x159d:0x15dd]), window=list(prg[0x23fc:0x24fc]),
        bg=list(prg[0x5c64:0x5c98]), snap=list(prg[0x5d47:0x5d4d]),
        axeDraw=list(prg[0x19f9:0x1a25]), axeTest=list(prg[0x5d26:0x5d2d]),
        slotBegin=list(prg[0x150a:0x1511]),
        skipPair=list(prg[0x155d:0x1589]),
        prep=list(prg[0x1522:0x1554]), advance=list(prg[0x1589:0x1595]),
        axePage=list(prg[0x161d:0x1656]),
        axeWin=list(prg[0x5e0e:0x5e18]),
        queueReset=list(prg[0x80:0xde]),
        gate=list(prg[0x2f6f:0x2f93]), cycle=list(prg[0x12b0:0x12f7]),
        jump=list(prg[0xe04:0xe19]),
        sweep=list(prg[0x2f01:0x2f10]),
        group=list(prg[0x4753:0x4757]),
        plant=list(prg[0x194a:0x1957]), fish=list(prg[0x44bc:0x44ca]),
        stop=list(prg[0x47c9:0x47d1]),
        slots=list(prg[0x4047:0x405f]), code=list(prg[0x406b:0x41d5]), reset=list(prg[0x1bf8:0x1c03]))


def prove(prg):
    with tempfile.TemporaryDirectory() as directory:
        src = Path(directory) / "CastleCode.lean"
        src.write_text(generate(prg))
        result = subprocess.run(["nice", "ionice", "-c", "3", "lake", "env", "lean", str(src)],
                                text=True, stdout=subprocess.PIPE)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        if "'Renderer.layout' depends on axioms: [propext]" not in result.stdout.splitlines():
            raise ValueError("missing column proof or unexpected axioms")
        for name in ("lateLatch", "sixthWaits", "injectedClear", "frontRecord", "restartGate",
                     "ScreenCode.PipeTile.boundary", "ScreenCode.PipeTile.fifthStart",
                     "ScreenCode.PipeTile.raisedEntry",
                     "ScreenCode.PipeTile.wallMove",
                     "ScreenCode.PipeTile.raisedFromWall",
                     "ScreenCode.PipeTile.tileDispatch",
                     "ScreenCode.PipeTile.siteHit",
                     "ScreenCode.PipeTile.fromTile",
                     "ScreenCode.PipeTile.raisedFromTile",
                     "ScreenCode.PipeTile.shortFoot",
                     "ScreenCode.PipeTile.bodyHit",
                     "ScreenCode.PipeTile.touchBounds",
                     "ScreenCode.PipeTile.raisedFromLanding",
                     "ScreenCode.DropCode.setup", "ScreenCode.DropCode.copy",
                     "ScreenCode.DropCode.actual", "ScreenCode.DropCode.exact",
                     "ScreenCode.forcedRight", "ScreenCode.falling", "ScreenCode.control",
                     "ScreenCode.sideCall", "ScreenCode.aligned", "ScreenCode.reloadTimer",
                     "ScreenCode.decrement", "ScreenCode.start", "ScreenCode.init", "ScreenCode.arm",
                     "ScreenCode.waitGate", "ScreenCode.columns", "ScreenCode.timer",
                     "ScreenCode.expiry", "ScreenCode.display", "ScreenCode.visit_iff",
                     "ScreenCode.optimal", "ScreenCode.bus", "RandomClock.seed", "RandomClock.correct", "RandomClock.ranges",
                     "RandomClock.forced", "RandomClock.attainable",
                     "Critical.boxHit", "Critical.cross", "Critical.activeCheck",
                     "Critical.injuryCheck", "Critical.axisSwitch", "Critical.impossible",
                     "Critical.optimal", "rewind", "shift", "air", "playerGuard", "fence", "serviced",
                     "directLimit", "groupLimit", "scheduled", "noOrdinary", "plantLimit",
                     "fishLimit", "stopClears", "sites", "reserved", "available",
                     "zeroCode", "behindRetries", "lastOpportunity",
                     "skipped", "rejectAhead", "tailData", "comparisons", "resetRange",
                     "resetBoundary", "resetCursor", "axeRecordBound",
                     "highStep", "selectStep", "nextPair", "pageUpdate", "axePage", "drawAxe", "hitAxe", "stopped", "finalOnly", "canFinish",
                     "free_iff", "freeOptimal", "freeInputOptimal",
                     "metered", "raisedFromScroll", "raisedOther", "rewindRaised", "rewindTurn", "clockMinimum", "clockInput",
                     "scrollGate", "areaCode", "meterStep", "columnStep",
                     "flow_iff", "pick_iff", "journey_iff", "run_iff", "axeOptimal", "inputOptimal",
                     "decodeFlag", "readLoop", "armedFlag", "dispatchGuard", "taskGuard", "locations", "layout",
                     "credit", "radius", "selected", "waterGate", "pipeColumns"):
            if not any(f"'{name}' {expected}" in result.stdout.splitlines() for expected in (
                    "does not depend on any axioms", "depends on axioms: [propext]",
                    "depends on axioms: [propext, Quot.sound]",
                    "depends on axioms: [propext, Classical.choice, Quot.sound]")):
                raise ValueError(("unexpected proof", name))


def exercise_landing(cpu):
    """Exercise pad filtering and both feet up to the start of side collision."""
    ram = cpu.memory
    entries = hits = trials = 0
    # Two isolated lip cells. Include the outer neighbours of both
    # the support interval and the entry band, with and without a lip.
    for x, tile, speed, ground, pad in product(range(2419, 2446), (0, 16),
                                               (-1, 0, 1), (False, True), range(8)):
        ram[:0x800] = [0]*0x800
        ram[14], ram[0x74e], ram[0x1d] = 8, 3, 0 if ground else 1
        ram[0x6fc] = pad
        cpu.pc, cpu.sp = 0xb0e9, 0xfd
        reach(cpu, {0xb12b})
        blocked = ground and pad & 4 and pad & 3
        expected = (0, 0) if blocked else (pad & 4, pad & 3)
        if (ram[11], ram[12]) != expected:
            raise ValueError(("pad", ground, pad, ram[11:13]))
        # The movement and collision preamble may change player state.
        ram[0x1d], ram[0xeb], ram[0xce], ram[0x9f] = 2, 14, 64, speed % 256
        ram[0x6d], ram[0x86] = divmod(x, 256)
        ram[0x618:0x61a] = [tile, 17 if tile else 0]
        cpu.pc = 0xdcf6
        for _ in range(512):
            if cpu.pc == 0xdd5e and cpu.sp == 0xfd:
                break
            cpu.step()
        else:
            raise ValueError(("landing dispatch", x, tile, speed, hex(cpu.pc)))
        support = tile == 16 and speed >= 0 and x >= 2420
        entry = support and bool(expected[0]) and 2436 <= x <= 2444
        if (ram[0x1d] == 0, ram[14] == 3) != (support, entry):
            raise ValueError(("landing", x, tile, speed, ground, pad, ram[0x1d], ram[14]))
        hits += support
        entries += entry
        trials += 1
    print("landing", trials, "supports", hits, "entries", entries)


def exercise_touch(cpu):
    """Run the foot and side paths together, including an adjacent floor control."""
    ram = cpu.memory
    cases = hits = lower = 0
    for x, floor, h, speed, face, neighbour in product(
            range(2419, 2424), (96, 112), range(5), range(41), range(4), (0, 20)):
        y = floor + h
        ram[:0x800] = [0]*0x800
        ram[0x6d], ram[0x86] = divmod(x, 256)
        ram[0x57], ram[0x705], ram[0x400] = speed, 248, 48
        ram[0xce], ram[0xeb], ram[0x490], ram[29], ram[0x33] = y, 14, 255, 1, face
        ram[0x618], ram[0x628], ram[0x638], ram[0x648] = 16, 20, 20, 98
        ram[0x637 if floor == 96 else 0x647] = neighbour
        cpu.pc, cpu.sp = 0xdcf6, 0xfd
        probed = []
        for _ in range(768):
            if cpu.pc == 0xdd76 and ram[0] == 1:
                probed.append((cpu.y, cpu.a))
            if cpu.pc == 0xde02 and cpu.sp == 0xfd:
                break
            cpu.step()
        else:
            raise ValueError(("touch dispatcher", x, y, speed, face, neighbour, hex(cpu.pc)))
        supported = x >= 2420 or neighbour != 0
        got = (ram[29], ram[0xce], ram[0x6d]*256 + ram[0x86], ram[0x400],
               ram[0x57], ram[0x705], ram[0x490], probed)
        expected = (0 if supported else 1, floor if supported else y, x-1, 48,
                    0, 248, 254, [(19, 20)])
        if got != expected:
            raise ValueError(("touch", x, y, speed, face, neighbour, expected, got))
        cases += 1
        hits += supported
        lower += supported and x == 2419
    print("touch", hits, "landings in", cases, "including", lower, "on the adjacent tile")


def exercise_raised(cpu):
    """Run both side probes through the real solid-tile dispatcher."""
    ram = cpu.memory
    ram[:0x800] = [0]*0x800
    hits = cases = 0
    for x, y, v, pipe, state in product(range(2418, 2424), range(71, 120),
                                        range(-40, 41), (False, True), (1, 2)):
        cases += 1
        ram[0x6d], ram[0x86] = divmod(x, 256)
        ram[0xce], ram[0x57], ram[0x705] = y, v % 256, 255
        ram[0xeb], ram[0x490], ram[29] = 14, 255, state
        ram[0x618], ram[0x628], ram[0x638] = (16, 20, 20) if pipe else (0, 0, 0)
        cpu.pc, cpu.sp = 0xdd5e, 0xfd
        # The first right probe samples (X+13, Y+24). At Y=88 it moves
        # from the lip to the pipe body. The left probes must miss.
        hit = pipe and x >= 2419 and y >= 72
        tile = (16 if y < 88 else 20) if hit else 0
        probes = []
        walls = []
        # The wall response is called via JSR. Stop at the enclosing RTS.
        for _ in range(512):
            if cpu.pc in (0xdd76, 0xdf9d, 0xddff) and cpu.x != 0:
                raise ValueError(("unexpected X", hex(cpu.pc), cpu.x, x, y, v, pipe, state))
            if cpu.pc == 0xdd76:
                probes.append((ram[0], cpu.y, cpu.a, bool(cpu.p & cpu.ZERO)))
            if cpu.pc == 0xddff:
                walls.append(ram[0])
            if cpu.pc in (0xdd9b, 0xde02) and cpu.sp == 0xfd:
                break
            cpu.step()
        else:
            raise ValueError(("raised dispatcher", x, y, v, pipe, hex(cpu.pc)))
        if probes != [(2, 17, 0, True), (1, 19, tile, not hit)] or walls != ([1] if hit else []):
            raise ValueError(("raised probes", x, y, v, pipe, probes, walls))
        hits += hit
        expected = (x-int(hit and v >= 0), 0 if hit and v >= 0 else v % 256,
                    255, 254 if hit else 255)
        actual = (256*ram[0x6d]+ram[0x86], ram[0x57], ram[0x705], ram[0x490])
        if actual != expected:
            raise ValueError(("raised side", x, y, v, tile, expected, actual))
    print("raised dispatcher", hits, "hits in", cases)


def exercise_camera(cpu):
    ram = cpu.memory
    for rem, task, ctrl in product(range(256), range(8), (0, 6)):
        ram[0x73d], ram[0x71f], ram[0x773] = rem, task, ctrl
        cpu.pc = 0xaf6f
        stop = reach(cpu, {0xaf8f, 0xaf92})
        # The BMI after CMP treats 160..255 as below threshold.
        enter = ctrl != 6 and (task != 0 or 32 <= rem < 160)
        after = rem-32 if enter and not task else rem
        if (stop == 0xaf8f, ram[0x73d]) != (enter, after):
            raise ValueError(("camera gate", rem, task, ctrl, stop, ram[0x73d]))
        if enter:
            cpu.pc, cpu.sp = 0x92b0, 0xfd
            entry = reach(cpu, {0x92db, 0x88ae, 0x93fc})
            want = (0x92db, 0x88ae, 0x88ae, 0x93fc)[(task-1) % 4]
            if entry != want or ram[0x71f] != (task or 8):
                raise ValueError(("camera dispatch", task, entry, want))
            cpu.pc = 0x92bf
            reach(cpu, {0x92c4, 0x92c7})
            if ram[0x71f] != (task-1) % 8:
                raise ValueError(("camera decrement", task))
    for col in range(4096):
        ram[0x725], ram[0x726] = divmod(col, 16)
        cpu.pc = 0x92db
        reach(cpu, {0x92f6})
        if 16*ram[0x725] + ram[0x726] != (col+1) % 4096:
            raise ValueError(("column", col))
    print("camera gates", 4096, "columns", 4096)


def exercise_slots(cpu):
    ram = cpu.memory
    # Simulate arbitrary X on entry, then preserve it across both calls.
    for x in range(256):
        cpu.pc, cpu.x = 0xaf01, x
        for slot in range(6):
            reach(cpu, {0xaf05, 0xaf10})
            if (cpu.pc, cpu.x, ram[8]) != (0xaf05, slot, slot):
                raise ValueError(("slot order", x, slot, cpu.pc, cpu.x, ram[8]))
            cpu.pc = 0xaf0b
        if reach(cpu, {0xaf05, 0xaf10}) != 0xaf10:
            raise ValueError(("extra slot", x))
    ram[0xe9], ram[0xea] = 0x1f, 0x9e
    for slot, offset, first in product(range(6), range(57), range(256)):
        cpu.pc, cpu.x, cpu.y, cpu.a = 0xc150, slot, offset, first
        stop = reach(cpu, {0xc164, 0xc163})
        if (stop == 0xc164) != (slot < 5 or first & 15 == 14):
            raise ValueError(("ordinary filter", slot, offset, first, stop))
    # Supply a synthetic second byte in RAM to exercise the type exception.
    ram[0xe9], ram[0xea] = 0, 4
    for second in range(256):
        cpu.pc, cpu.x, cpu.y, cpu.a, ram[0x401] = 0xc150, 5, 0, 0, second
        if (reach(cpu, {0xc164, 0xc163}) == 0xc164) != (second & 63 == 46):
            raise ValueError(("special type", second))
    print("ordinary", 6*57*256, "synthetic types", 256)
    for mask in range(64):
        ram[15:21] = [(mask >> i) & 1 for i in range(6)]
        cpu.pc = 0xc750
        end = reach(cpu, {0xc75b, 0xc784})
        index = next((i for i in range(5) if not ram[15+i]), 5)
        if (end, cpu.x) != (0xc784 if index == 5 else 0xc75b, index):
            raise ValueError(("group", mask, end, cpu.x))
        cpu.pc = 0x994a
        reach(cpu, {0x9956})
        if (cpu.x, bool(cpu.p & cpu.CARRY)) != (index, index == 5):
            raise ValueError(("plant search", mask, cpu.x, cpu.p))

    for slot, hard in product(range(6), range(256)):
        cpu.pc, cpu.x, ram[0x6cc] = 0xc4bc, slot, hard
        stop = reach(cpu, {0xc44e, 0xc4ca})
        if (stop == 0xc4ca) != (slot < 3 + bool(hard)):
            raise ValueError(("fish cap", slot, hard, stop))

    # A queue entry writes the live bit BEFORE initialisation. Check the
    # jump tables and the final bit, including a full lower bank.
    for queue, slot, timer, hard in product((20, 24), range(6), (0, 1), (0, 1)):
        ram[:0x800] = [0]*0x800
        ram[15:15+slot] = [1]*slot
        ram[8], ram[0x6cd], ram[0x78f], ram[0x6cc] = slot, queue, timer, hard
        cpu.pc, cpu.sp, cpu.x, cpu.p = 0xc12f, 0xfd, slot, cpu.UNUSED
        reach(cpu, {0xc138})
        end = reach(cpu, {0xc44e, 0xc548, 0xc7d0})
        expected = 0xc7d0 if queue == 24 else 0xc44e if timer or slot >= 3+hard else 0xc548
        if (end, ram[15+slot], ram[0x6cd], ram[0x6cb]) != (
                expected, int(queue == 20), 0, 20 if queue == 20 else 0):
            raise ValueError(("queue", queue, slot, timer, hard, end, ram[15+slot]))
    # Only the final dispatch can rewind. The negative control
    # fills the sixth slot with a live enemy before the sweep.
    for last in (0, 1):
        ram[15:21] = [1]*5 + [last]
        ram[0x75f], ram[0x725], ram[0x726], ram[0x745] = 7, 16, 0, 12
        ram[0x71f], ram[0xce], ram[0x1d] = 0, 128, 0
        for slot in range(6):
            cpu.pc, cpu.sp, cpu.x = 0xc047, 0xfd, slot
            stop = reach(cpu, {0xc882, 0xc11c, 0xc12f})
            if stop != (0xc11c if slot == 5 and not last else 0xc882):
                raise ValueError(("last dispatch", last, slot, stop))
    print("plants", 64, "fish", 6*256, "queue", 48)


def exercise_collision(cpu):
    ram = cpu.memory

    def trial(x, u, v, change=None, y=85):
        ram[:0x800] = [0]*0x800
        ram[8], ram[9], ram[14], ram[23] = 1, 108, 8, 45
        ram[0xb5], ram[0xce] = 1, y
        for ix, iy, kind, left, top, box in (
                (0, 0, 1, x, y, [x+3, y+20, x+13, y+32]),
                (2, 1, 10, u, v, [u, v+2, u+16, v+21])):
            ram[0x3ad+iy], ram[0x3b8+iy], ram[0x499+ix] = left, top, kind
            cpu.pc, cpu.x, cpu.y, cpu.sp = 0xe29c, ix, iy, 0xfd
            reach(cpu, {0xe2dd})
            addr = 0x4ac + 4*ix
            if ram[addr:addr+4] != box:
                raise ValueError(("box", ix, x, u, v, ram[addr:addr+4]))
        if change:
            ram[change[0]] = change[1]
        cpu.pc, cpu.x, cpu.y = 0xd853, 1, 0
        stop = reach(cpu, {0xd84c, 0xd880, 0xd8f8, 0xd795, 0xd955})
        return stop, ram[14], ram[0x492]

    count = 0
    for dx, y, v in product((6, 7, 8, 9), (81, 85), (95, 96)):
        for x in range(240-dx):
            result = trial(x, x+dx, v, y=y)
            if result != (0xd955, 11, 1):
                raise ValueError(("critical", x, dx, y, v, result))
            count += 1
    for addr, value, stop in ((9, 109, 0xd84c), (0x79f, 1, 0xd795),
                              (0x79e, 1, 0xd955), (0x492, 1, 0xd8f8),
                              (0x3d9, 1, 0xd880), (31, 32, 0xd880)):
        result = trial(132, 140, 95, (addr, value))
        if result[:2] != (stop, 8):
            raise ValueError(("disabled collision", addr, result))
    if trial(132, 146, 95) != (0xd880, 8, 0) or trial(132, 140, 83) != (0xd880, 8, 0):
        raise ValueError("separated boxes")
    print("critical collisions", count)


def exercise_pages(cpu):
    ram = cpu.memory
    for index, page in product((8, 9, 10), range(256)):
        cpu.pc, cpu.y = 0xc0ae, index
        ram[0x72a:0x72d] = [page, 1, 104]
        reach(cpu, {0xc0cb})
        if ram[0x72a:0x72d] != [(page-4) % 256, 0, (10, 38, 64)[index-8]]:
            raise ValueError(("object reset", index, page, ram[0x72a:0x72d]))
    ram[0xe7], ram[0xe8] = 0xfc, 0xa3
    for timer, skipped in product(range(256), (0, 1)):
        ram[8], ram[0x728], ram[0x729], ram[0x730] = 0, 0, skipped, timer
        cpu.pc, cpu.x = 0x9571, 2
        stop = reach(cpu, {0x9508, 0x9588})
        expected = timer if timer >= 128 else (timer-1) % 256
        if ram[0x730] != expected or (stop == 0x9508) != bool(skipped):
            raise ValueError(("slot zero", timer, skipped, stop, ram[0x730]))
    # Unequal pages at the normal comparison, including behind
    # cases absent from the 19 replay windows.
    for cursor, page, low, carry in product(range(80, 110, 2), (13, 14, 16), range(16), (0, 1)):
        cpu.pc, cpu.x, cpu.y, cpu.sp = 0x955d, 0, cursor, 0xfd
        cpu.p = (cpu.p & ~1) | carry
        ram[8], ram[0x730] = 0, 255
        ram[0x725], ram[0x726], ram[0x728], ram[0x729] = 15, low, 0, 0
        ram[0x72a:0x72d] = [page, 1, cursor]
        reach(cpu, {0x9571})
        if (ram[0x72c], ram[0x729]) != (cursor + 2*(page < 15), int(page < 15)):
            raise ValueError(("page decision", cursor, page, low, carry))
    for offset, page, latch in product(range(0, 110, 2), (0, 12, 255), (0, 1, 255)):
        a, b = ram[0xa3fc+offset:0xa3fe+offset]
        cpu.pc, cpu.y, cpu.a = 0x9522, offset+1, b
        ram[0x72a:0x72d] = [page, latch, offset]
        reach(cpu, {0x9554, 0x955d, 0x956e})
        expected = (page, latch)
        if not latch:
            if b >= 128:
                expected = ((page+1) % 256, 1)
            elif a % 16 == 13 and b < 64:
                expected = (b % 32, 1)
        if tuple(ram[0x72a:0x72c]) != expected:
            raise ValueError(("object page", offset, page, latch, expected))
        cpu.pc = 0x9589
        reach(cpu, {0x9594})
        if ram[0x72a:0x72d] != [expected[0], 0, offset+2]:
            raise ValueError(("object advance", offset, page, latch))


def exercise_axe(cpu):
    ram = cpu.memory
    # Exercise every parser page and low nibble with and without
    # the special page-skip flag, keeping the decoded axe page fixed.
    ram[0xe7], ram[0xe8], ram[0x72c], ram[0x72a] = 0xfc, 0xa3, 104, 18
    for page, low, skip in product(range(256), range(16), (0, 1)):
        ram[0x725], ram[0x726], ram[0x728] = page, low, skip
        cpu.pc = 0x961d
        accepted = reach(cpu, {0x9635, 0x9645, 0x9656}) == 0x9656
        if accepted != ((page, low, skip) == (18, 13, 0)):
            raise ValueError(("axe page", page, low, skip, accepted))
    for obj, row, tile in ((2, 6, 197), (3, 7, 12), (4, 8, 137)):
        ram[0], cpu.pc = obj, 0x9a09
        reach(cpu, {0x9b7d})
        if (cpu.x, cpu.a) != (row, tile):
            raise ValueError(("axe draw", obj, cpu.x, cpu.a))
    for tile in range(256):
        ram[0x770], ram[0x772] = 1, 3
        cpu.a, cpu.pc = tile, 0xdd26
        stop = reach(cpu, {0xdd2d, 0xde18})
        expected = (0xde18, 2, 0) if tile == 197 else (0xdd2d, 1, 3)
        if (stop, ram[0x770], ram[0x772]) != expected:
            raise ValueError(("axe collision", tile, stop, ram[0x770], ram[0x772]))


def exercise_intro(prg):
    cpu = MPU()
    ram = cpu.memory
    ram[0x8000:] = prg
    for left, right in product(range(256), repeat=2):
        ram[0x6fc:0x6fe] = [left, right]
        cpu.pc = 0x8245
        accepted = reach(cpu, {0x8258, 0x82d8}) == 0x82d8
        if accepted != ((left | right) in (16, 144)):
            raise ValueError(("saved menu bytes", left, right))
    for phase, timer in product(range(21), range(256)):
        values = [(phase+i*timer) % 256 for i in range(36)]
        values[32] = timer
        ram[0x77f:0x7a4] = [phase, *values]
        cpu.pc = 0x8100
        for _ in range(187):
            if cpu.pc == 0x8119:
                break
            cpu.step()
        expected = [(phase-1) % 21]
        expected.extend(max(0, b-1) if not phase or i <= 20 else b
                        for i, b in enumerate(values))
        if cpu.pc != 0x8119 or ram[0x77f:0x7a4] != expected:
            raise ValueError(("timer loop", phase, timer, cpu.pc))
        cpu.pc = 0x889d
        if (reach(cpu, {0x88a2, 0x88ad}) == 0x88a2) != (expected[33] == 0):
            raise ValueError(("screen gate", phase, timer))
    print("py65 checked 65536 menu pairs and 5376 timer and screen gates")


def exercise_random(prg):
    cpu = MPU()
    ram = cpu.memory
    ram[0x8000:] = prg
    for byte in range(256):
        ram[0x7a8] = byte
        cpu.pc = 0x8034
        reach(cpu, {0x803c})
        if ram[0x7a7:0x7a9] != [0xa5, byte]:
            raise ValueError(("seed", byte))
        cpu.x = 1
        cpu.pc = 0xd0de
        reach(cpu, {0xd0ea})
        if ram[0x6dc] != (33, 65, 17, 49)[byte % 4]:
            raise ValueError(("range", byte, ram[0x6dc]))
    for word in range(65536):
        tail = [(word * i + word // 256) % 256 for i in range(1, 6)]
        ram[0x7a7:0x7ae] = [word // 256, word % 256, *tail]
        before = int.from_bytes(ram[0x7a7:0x7ae], "big")
        cpu.pc = 0x811b
        reach(cpu, {0x8138})
        expected = (before >> 1) | ((((word >> 9) ^ (word >> 1)) & 1) << 55)
        if int.from_bytes(ram[0x7a7:0x7ae], "big") != expected:
            raise ValueError(("rotation", word, tail))
    print("py65 checked 256 seed and range inputs and 65536 rotations")


def exercise(prg):
    exercise_intro(prg)
    exercise_random(prg)
    cpu = MPU()
    ram = cpu.memory
    ram[0x8000:] = prg
    exercise_landing(cpu)
    exercise_raised(cpu)
    exercise_touch(cpu)
    exercise_collision(cpu)
    exercise_pages(cpu)
    exercise_axe(cpu)
    exercise_camera(cpu)
    exercise_slots(cpu)

    # Check all Y offsets, including reads beyond the terminator,
    # and the exact wrap boundary for every incoming flag byte.
    ram[0xe7], ram[0xe8] = 0xfc, 0xa3
    for offset, flag in product(range(256), repeat=2):
        ram[0x745] = flag
        cpu.pc, cpu.y = 0x95d2, offset
        reach(cpu, {0x95dd})
        expected = (flag + int(ram[0xa3fc+offset] & 127 == 75)) % 256
        if ram[0x745] != expected:
            raise ValueError(("decode", offset, flag, ram[0x745], expected))
    for offset in (19, 43, 79):
        ram[0x745] = 0
        for n in range(1, 257):
            cpu.pc, cpu.y, ram[8] = 0x959d, offset-1, n % 256
            reach(cpu, {0x95dd})
            if (ram[0x745], cpu.x, cpu.y, ram[7]) != (n % 256, ram[8], offset, 0x22):
                raise ValueError(("wrap", offset, n, ram[0x745]))
    print("decode", 256*256, "and three wrap controls")

    def trial(page, y, state, flag=1, column=0):
        ram[0x75f], ram[0x725], ram[0x726], ram[0x745] = 7, page, column, flag
        ram[0x71a], ram[0x739] = page-2, 44
        ram[0xce], ram[0x1d] = y, state
        cpu.pc, cpu.sp, cpu.p = 0xc0cc, 0xfd, cpu.UNUSED
        stop = reach(cpu, {0xc11f, 0xc12f})
        actual = stop, ram[0x71a], ram[0x739]
        reset = flag != 0 and column == 0 and (y, state) != (240, 0)
        expected = (0xc11f, page-6, 0) if reset else (0xc12f, page-2, 44)
        if actual != expected:
            raise ValueError((page, y, state, flag, column, actual, expected))
        return int(reset)

    for page in (6, 11, 16):
        count = sum(trial(page, y, state) for y in range(256) for state in range(256))
        trial(page, 0, 0, flag=0)
        trial(page, 0, 0, column=1)
        trial(page, 0, 0, flag=255)
        print(page, count, "rewinds out of 65536, plus three controls")

    # Cover all incoming movement bytes below the floor cutoff,
    # with both branches of the high-byte and swimming tests.
    ram[14], ram[0x716] = 8, 0
    for y, state, high, water in product(range(207, 256), range(256), (1, 2), (0, 1)):
        ram[0xce], ram[0x1d], ram[0xb5], ram[0x704] = y, state, high, water
        cpu.pc = 0xdc64
        stop = reach(cpu, {0xdc97, 0xdc98})
        expected = 1 if water else 2 if state in (0, 3) else state
        if (stop, ram[0xce], ram[0x1d]) != (0xdc97, y, expected):
            raise ValueError(("collision", y, state, high, water, stop, ram[0x1d]))
    print("collision", 49*256*2*2)
    for y in range(256):
        ram[0xce] = y
        cpu.pc = 0xdd47
        reach(cpu, {0xdd4d})
        if ram[0xce] != y & 240:
            raise ValueError(("alignment", y))
    # With collision disabled the very same pair survives. Also
    # exercise the real transition from the dispatcher to the guard.
    for disabled, expected in ((0, 0xc11f), (1, 0xc12f)):
        ram[0x716], ram[0xb5], ram[0x704], ram[0xce], ram[0x1d] = disabled, 1, 0, 240, 0
        cpu.pc = 0xdc64
        reach(cpu, {0xdc97})
        ram[0x75f], ram[0x725], ram[0x726], ram[0x745] = 7, 16, 0, 1
        ram[0x71f], ram[0x14], ram[0x71a] = 5, 0, 14
        cpu.pc, cpu.x, cpu.sp = 0xc047, 5, 0xfd
        stop = reach(cpu, {0xc11f, 0xc12f})
        if stop != expected:
            raise ValueError(("guard control", disabled, stop))
    for slot, task, live in product(range(6), range(256), (0, 1)):
        ram[0x0f+slot], ram[0x71f] = live, task
        cpu.pc, cpu.x, cpu.sp = 0xc047, slot, 0xfd
        stop = reach(cpu, {0xc0cc, 0xc882, 0xc06a})
        expected = 0xc882 if live else 0xc06a if task % 8 == 7 else 0xc0cc
        if stop != expected or cpu.sp != 0xfd:
            raise ValueError(("dispatcher", slot, task, live, stop, cpu.sp))
    print("dispatcher", 6*256*2)

    # Run the two comparison blocks with a latched row-14 position.
    records = (896, 1328, 2128, 2544, 3392, 3648, 4336, 1056)
    ordinary = (944, 1120, 2048, 2080, 2224, 2256, 2480, 2512, 4368, 4464, 4688, 4720, 5008)
    for slot in range(6):
        first = {}
        for edge in range(5001):
            ram[0x71b], ram[0x71d] = divmod(edge+255, 256)
            cpu.pc, cpu.x = 0xc164, slot
            reach(cpu, {0xc175})
            if ram[6]*256+ram[7] != (edge+303)//16*16:
                raise ValueError(("lookahead", slot, edge))
            check_ordinary = 3072 <= edge+255 < 4320 or edge+255 in (2512, 4320)
            for record in records + (ordinary if check_ordinary else ()):
                ram[0x6e+slot], ram[0x87+slot] = divmod(record, 256)
                cpu.pc, cpu.a = 0xc1b6, record % 256
                stop = reach(cpu, {0xc1c0, 0xc1d5, 0xc216})
                expected = (0xc1c0 if record < edge+255 else
                            0xc1d5 if record <= edge+303 else 0xc216)
                if stop != expected:
                    raise ValueError(("gate", edge, slot, record, stop, expected))
                if record in ordinary and stop == 0xc1d5 and 3072 <= edge+255 < 4320:
                    raise ValueError(("ordinary enemy admitted", slot, edge, record))
                if stop != 0xc216:
                    first.setdefault(record, edge)
        print("first", slot, [first[x] for x in records])


def variants(pads):
    # Run through the second and third loops without entering a pipe.
    second = pads[:16181] + [(385, 0)] + [(129, 0)]*78
    third = (pads[:16488] + [(129, 0)]*33 + [(385, 0)]*30 + [(129, 0)]*35
             + [(385, 0)]*32 + [(129, 0)]*89)
    far = (pads[:16488] + [(129, 0)]*33 + [(385, 0)]*30 + [(129, 0)]*35
           + [(385, 0)]*3 + [(129, 0)]*23 + [(32, 0)]*8 + [(0, 0)]*170)
    # Brake one tick earlier, keep the old pipe destination and enter it.
    retry = (pads[:16487] + [(64, 0)] + pads[16488:16530] + pads[16531:16540]
             + [(32, 0)]*9 + [(0, 0)]*170)

    return second, third, far, retry


def play(core, rom, movie):
    pads = read_movie(movie, rom)[2:]
    second, third, far, retry = variants(pads)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)

        def collect(inputs):
            rows = {}
            rewound = False

            def capture(frame, r):
                nonlocal rewound
                if frame >= 15221:
                    edge, _, col, *_ = sample(r)
                    if r[0x772] == 3 and edge+255 != r[0x71b]*256+r[0x71d]:
                        raise ValueError(("right edge", frame, edge))
                    if frame in (15915, 16352):
                        rewound = False
                    elif frame > 15915 and rows[frame-1][1]-col == 64:
                        rewound = True
                    if not rewound and r[0x772] == 3 and r[14] in (8, 3):
                        allowed = ()
                        if 15915 <= frame < 16352 and 1792 <= edge < 2560:
                            allowed = (4, 24)
                        elif 16352 <= frame and 3072 <= edge < 3840:
                            allowed = (20, 4, 10)
                        if allowed:
                            for addr, value in enumerate(r[0x500:0x6a0]):
                                if value == 16 and 16*(addr//208)+addr%16 not in allowed:
                                    raise ValueError(("unexpected pipe lip", frame, addr))
                    rows[frame] = (edge, col, r[0x745], r[0x750] % 128, r[0x751],
                                   256*r[109]+r[134], r[14], r[0x772], r[206], r[29],
                                   r[0x400], r[0x755])

            for _ in replay(core, path, rom, inputs, after_frame=capture):
                pass
            return rows

        def inspect(rows, start, end, page, rewind=None):
            lag = 0
            events = []
            for tick in range(start, end+1):
                edge, col, flag, _, _, _, _, task, y, state, *_ = rows[tick]
                lag = max(lag, edge+384-16*col)
                if task != 3 or lag > 127 or col > 16*page:
                    raise ValueError(("parser", tick, rows[tick]))
                if tick == end:
                    continue
                change = rows[tick+1][1] - col
                if change == -64:
                    if col != 16*page or not flag or (y, state) == (240, 0):
                        raise ValueError(("loop guard", tick, rows[tick]))
                    events.append(tick+1)
                    print("rewind", page, tick+1, edge, rows[tick+1][0], flag, y, state)
                elif change not in (0, 1):
                    raise ValueError(("column jump", tick, change))
            if events != ([] if rewind is None else [rewind]):
                raise ValueError(("missing or extra loop", page, events))
            print("prefix", start, end, "peak", max(rows[i][0] for i in range(start, end+1)),
                  "max lag", lag)

        def raised(label, rows, *, expect_loop=False):
            peak = 0
            for frame in range(15915, max(rows)+1):
                edge, col, _, _, _, x, mode, task, *_ = rows[frame]
                if frame == 15915 and (edge, col, x) != (1792, 136, 1848):
                    raise ValueError(("raised entry", label, rows[frame]))
                if frame > 15915 and rows[frame-1][1]-col == 64:
                    camera, before, armed = rows[frame-1][:3]
                    if (not expect_loop or before != 176 or not armed
                            or peak < camera+76 or frame-1-15915 < 268):
                        raise ValueError(("raised rewind", label, frame, peak, rows[frame-1]))
                    print("raised", label, frame, camera, peak, peak-camera)
                    return
                if frame > 15915 and edge > rows[frame-1][0]:
                    old, saved = rows[frame-1][0], rows[frame-1][-1]
                    if edge > old+4 or saved < 80 or old+saved > peak:
                        raise ValueError(("raised scroll", label, frame, peak, old, saved, edge))
                peak = max(peak, x)
                if frame >= 15923 and 2*(peak-1860) > 5*(frame-15923):
                    raise ValueError(("raised opening", label, frame, peak))
                if not 136 <= col <= 176 or 16*col > edge+384 or 2*(peak-1848) > 5*(frame-15915):
                    raise ValueError(("raised bound", label, frame, peak, rows[frame]))
                if mode != 8 or task != 3:
                    if expect_loop or mode != 3 or not 2436 <= x <= 2444:
                        raise ValueError(("raised exit", label, frame, rows[frame]))
                    print("raised", label, frame, edge, peak, peak-edge)
                    return
            raise ValueError(("missing raised exit", label))

        def approach(label, rows, *, expect_loop=False):
            # Stop at the first portal, death or rewind. Keep the last
            # pre-reset snapshot, since the loop subtracts four pages.
            peak = 0
            looped = False
            for frame in range(16352, max(rows)+1):
                edge, col, _, _, _, _, mode, task, *_ = rows[frame]
                if frame == 16352 and (edge, col) != (3072, 216):
                    raise ValueError(("turn entry", label, rows[frame]))
                if frame > 16352 and rows[frame-1][1]-col == 64:
                    looped = True
                    if rows[frame-1][1] != 256 or frame-1-16352 < 214:
                        raise ValueError(("turn rewind", label, frame, rows[frame-1]))
                    break
                if mode != 8 or task != 3:
                    break
                if col < 216 or 16*col > edge+384 or edge-3072 > 3*(frame-16352):
                    raise ValueError(("turn bound", label, frame, rows[frame]))
                peak = max(peak, edge)
            if looped != expect_loop or (not looped and mode != 3):
                raise ValueError(("unexpected turn exit", label, frame, rows[frame]))
            print("turn", label, frame, peak, col, mode)

        original = collect(pads[:17865])
        approach("original", original)
        for start, end, page, target, x in (
                (15221, 15745, 6, (101, 7), 1328),
                (15915, 16182, 11, (101, 12), 2544),
                (16352, 16547, 16, (2, 0), 3648),
                (16717, 17413, None, (101, 16), 1056)):
            if page:
                inspect(original, start, end, page, 15739 if page == 6 else None)
            peak = max(original[i][0] for i in range(start, end+1))
            if original[end][3:5] != target or peak+303 < x:
                raise ValueError(("destination", end, original[end], peak))
        if original[17865][0]+640 < 4816 or original[17865][5] < 4804:
            raise ValueError("axe position")
        raised("original", original)
        high = collect(second)
        inspect(high, 15915, 16260, 11, 16260)
        raised("loop", high, expect_loop=True)
        loop = collect(third)
        inspect(loop, 16352, 16707, 16, 16707)
        approach("loop", loop, expect_loop=True)
        for bits in product((0, 1), repeat=4):
            mask = sum(x*y for x, y in zip(bits, (256, 1, 64, 128)))
            start = collect(pads[:15915] + [(mask, 0)]*8)
            first = max(256*start[i][5]+start[i][-2] for i in range(15915, 15924))
            if first > 1860*256:
                raise ValueError(("raised opening peak", mask, first))
            print("opening", mask, first/256)
            inputs = second[:16240] + [(mask, 0)]*40 + [(129, 0)]*200
            raised(mask, collect(inputs), expect_loop=True)
            inputs = third[:16684] + [(mask, 0)]*40 + [(129, 0)]*200
            approach(mask, collect(inputs), expect_loop=True)
        later = collect(far)
        approach("far", later)
        inspect(later, 16352, 16620, 16)
        first = next(i for i in range(16621, 16791) if later[i][6:8] == (8, 3))
        if (later[16620][3:7] != (2, 0, 3652, 3) or first != 16790
                or later[first][5] != 56):
            raise ValueError(("far pipe", later[16620], first, later[first]))
        print("far", first-16620, later[first][5])
        wrong = collect(retry)
        approach("retry", wrong)
        inspect(wrong, 16352, 16548, 16)
        first = next(i for i in range(16549, 16719) if wrong[i][6:8] == (8, 3))
        if (wrong[16548][3:7] != (101, 1, 3403, 3) or first != 16718
                or wrong[first][5] != 312):
            raise ValueError(("retry", wrong[16548], first, wrong[first]))
        print("retry", first-16548, wrong[first][5])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("--replay", type=Path, nargs=2, metavar=("CORE", "HAPPY"))
    args = parser.parse_args()
    rom = read_rom(args.rom)
    prg = rom[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected World NTSC")
    prove(prg)
    exercise(prg)
    if args.replay:
        play(args.replay[0], rom, args.replay[1])


if __name__ == "__main__":
    main()
