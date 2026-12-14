# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Join the checked NTSC world stores, castle route and final collision."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

import check_castle_path
import check_warp
import check_world_three
import prove_accel
import prove_wall_render
from replay import read_rom


def scoped(text, namespace):
    imports, body = text.split("\n\n", 1)
    if not all(line.startswith("import ") for line in imports.splitlines()):
        raise ValueError("unexpected proof imports")
    return f"{imports}\n\nnamespace {namespace}\n{body}\nend {namespace}\n"


def flame_source(prg):
    text = Path(__file__).with_name("flame.lean.in").read_text()
    for name, start, end in (("INIT", 0xc59c, 0xc631), ("MOVE", 0xd1eb, 0xd220),
                             ("LIMIT", 0xd67a, 0xd6d6)):
        text = text.replace("#" + name, "#" + str(list(prg[start-0x8000:end-0x8000])))
    return scoped(text, "FlameCode")


def timer_source(prg):
    if len(prg) != 32768:
        raise ValueError("expected 32 KiB PRG")
    pages = [int.from_bytes(prg[i:i+256], "little") for i in range(0, len(prg), 256)]
    text = Path(__file__).with_name("timer-writes.lean.in").read_text()
    return scoped(text.replace("PAGES", str(pages)), "TimerCode")


def frenzy_source(prg):
    text = Path(__file__).with_name("frenzy.lean.in").read_text()
    for name, start, end in (("INIT", 0xc26c, 0xc2f0), ("DISPATCH", 0xc7a0, 0xc7b8),
                             ("JUMP", 0x8e04, 0x8e19), ("ONE", 0xc3a4, 0xc3a9),
                             ("TWO", 0xc4a8, 0xc4ad), ("THREE", 0xc5a3, 0xc5a8),
                             ("FOUR", 0xc63d, 0xc642), ("FIVE", 0xc69c, 0xc6a1)):
        text = text.replace("#" + name, "#" + str(list(prg[start-0x8000:end-0x8000])))
    text = text.replace("ENEMIES", str(list(prg[0x1e1f:0x1e59])))
    return scoped(text, "FrenzyCode")


def vacancy_source(prg):
    text = Path(__file__).with_name("vacancy.lean.in").read_text()
    for name, start, end in (("LIMIT", 0xd67a, 0xd6d6), ("CLEAR", 0xc998, 0xc9b0),
                             ("FALLBACK", 0xc216, 0xc22e), ("FLAME", 0xc59c, 0xc5cc),
                             ("TIMER", 0xd1d1, 0xd1eb), ("RESET", 0x8fe4, 0x8ff3),
                             ("ROOM", 0x90cc, 0x90e7), ("PAGE", 0x9071, 0x907d)):
        text = text.replace("#" + name, "#" + str(list(prg[start-0x8000:end-0x8000])))
    return scoped(text, "VacancyCode")


def check(directory, name, text, required, *, export=True):
    source = directory / f"{name}.lean"
    source.write_text(text)
    args = ["nice", "ionice", "-c", "3", "lake", "env", "lean", f"--root={directory}"]
    if export:
        args.extend(["-o", str(directory / f"{name}.olean")])
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(directory), env.get("LEAN_PATH")]))
    result = subprocess.run([*args, str(source)], env=env, stdout=subprocess.PIPE, text=True)
    print(result.stdout, end="", flush=True)
    result.check_returncode()
    for theorem in required:
        prefix = f"'{theorem}' depends on axioms: "
        expected = {prefix + "[propext, Classical.choice, Quot.sound]",
                    prefix + "[propext, Quot.sound]", prefix + "[propext]",
                    f"'{theorem}' does not depend on any axioms"}
        if expected.isdisjoint(result.stdout.splitlines()):
            raise ValueError(f"missing proof or unexpected axioms for {theorem}")


def continuation(prg):
    return Path(__file__).with_name("continue.lean.in").read_text().format(
        checkpoint=list(prg[0x11bd:0x1215]),
        title=list(prg[0x26c:0x31d]), players=list(prg[0x1251:0x12aa]),
        victory=list(prg[0x461:0x488]), pipe=list(prg[0x5f29:0x5f32]),
        lookup=list(prg[0x1c13:0x1c22]), pointers=list(prg[0x1cb4:0x1d70]),
        objects=list(prg[0x2e47:0x2ec0]), enemies=list(prg[0x2171:0x219b]))


def check_cartridge(prg, directory):
    if len(prg) != 32768:
        raise ValueError("expected 32 KiB PRG")

    def pages(start, size):
        if size == 256:
            return str(int.from_bytes(prg[start:start+size], "little"))
        half = size // 2
        return (f"if pc < {0x8000+start+half} then ({pages(start, half)}) "
                f"else ({pages(start+half, half)})")

    tests = "\n".join(f"example : read {0x8000+i} = {prg[i]} := by decide +kernel"
                      for i in (0, 255, 256, 0x3fff, 0x4000, 0x7fff))
    template = Path(__file__).with_name("cartridge.lean.in").read_text()
    source = template.replace("__PAGES__", pages(0, len(prg))).replace("__TESTS__", tests)
    check(directory, "Cartridge", source, [])
    test = directory / "Compare.lean"
    test.write_text("import Cartridge\ndef main : IO Unit := do\n"
                    "  let out ← IO.getStdout\n  out.write Cartridge.bytes\n")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(directory), env.get("LEAN_PATH")]))
    result = subprocess.run(["nice", "ionice", "-c", "3", "lake", "env", "lean",
                             "--run", str(test)], env=env, stdout=subprocess.PIPE, check=True)
    if result.stdout != prg:
        raise ValueError("Lean cartridge lookup disagrees with the supplied PRG")
    print("All 32768 program bytes match", flush=True)


def shared_image(text, names):
    """Replace only the ROM declarations in the standalone proof templates."""
    for name in names:
        marker = f"\ndef {name} "
        if text.count(marker) != 1:
            raise ValueError(f"expected a single {name} declaration")
        left = text.index(marker)
        right = text.index("\n\n", left)
        text = text[:left] + f"\nabbrev {name} := Cartridge.read" + text[right:]
    return "import Cartridge\n" + text


def check_movement(prg, directory):
    template = Path(__file__).with_name("contact-contracts.lean.in").read_text()
    source = "import Speedrun.ContactClock\n" + prove_accel.source(prg, skid=True) + template
    # Keep the movement table fast paths for symbolic execution. The kernel
    # checks their agreement with the full cartridge below.
    source = ("import Cartridge\n" + source[:source.index("-- An omitted byte")]
              + source[source.index("def rom :"):].replace("unextracted pc", "Cartridge.read pc"))
    check(directory, "MovementCode", scoped(source, "MovementCode"),
          ["MovementCode.coinExit", "MovementCode.contracts"])


def check_image(directory):
    text = Path(__file__).with_name("contact-image.lean.in").read_text()
    check(directory, "ContactImage", text, ["MovementCode.sameImage"])


def check_layout(prg, directory):
    check(directory, "WallCheck", prove_wall_render.source(prg, shared=True),
          ["WallCheck.clear", "WallCheck.layout"])


def check_coins(directory):
    source = Path(__file__).with_name("wall-coin.lean.in").read_text()
    check(directory, "CoinCode", scoped(source, "CoinCode"), ["CoinCode.tiles"])


def check_flow(prg, directory):
    check(directory, "ResumeCode", scoped(continuation(prg), "ResumeCode"),
          ["ResumeCode.checkpoints", "ResumeCode.menu", "ResumeCode.underwater", "ResumeCode.verified"])
    entry = Path(__file__).with_name("dispatch-path.lean.in").read_text()
    check(directory, "EntryCode", scoped(entry, "EntryCode"),
          ["EntryCode.nested", "EntryCode.heads", "EntryCode.last"])
    writes = Path(__file__).with_name("world-writes.lean.in").read_text()
    writes = writes.replace("#ENGINE", "#" + str(list(prg[0xe04:0xe19])))
    check(directory, "WorldBytes", scoped(writes, "WorldBytes"),
          ["WorldBytes.tagged", "WorldBytes.onlyRAMJump", "WorldBytes.otherRAM", "WorldBytes.engine",
           "WorldBytes.wrapped", "WorldBytes.isolatedData", "WorldBytes.started",
           "WorldBytes.allowed", "WorldBytes.routes"])
    indirect = Path(__file__).with_name("indirect-back.lean.in").read_text()
    check(directory, "IndirectCode", scoped(indirect, "IndirectCode"),
          ["IndirectCode.backward", "IndirectCode.audit"])
    castle = Path(__file__).with_name("castle-render.lean.in").read_text()
    check(directory, "RenderCode", scoped(castle, "RenderCode"),
          ["RenderCode.records", "RenderCode.loop", "RenderCode.setup", "RenderCode.world",
           "RenderCode.bounds", "RenderCode.loaded", "RenderCode.selected"])
    parser = Path(__file__).with_name("castle-parser.lean.in").read_text()
    check(directory, "ParserCode", scoped(parser, "ParserCode"),
          ["ParserCode.checked", "ParserCode.aliases", "ParserCode.cursors", "ParserCode.add",
           "ParserCode.passed", "ParserCode.parser", "ParserCode.preserve"])
    outer = Path(__file__).with_name("parser-outer.lean.in").read_text()
    check(directory, "OuterCode", scoped(outer, "OuterCode"),
          ["OuterCode.checked", "OuterCode.branches", "OuterCode.preserve"])
    classifier = Path(__file__).with_name("classifier.lean.in").read_text()
    check(directory, "ClassifierCode", scoped(classifier, "ClassifierCode"),
          ["ClassifierCode.code", "ClassifierCode.same"])
    pointer = Path(__file__).with_name("indirect-pointer.lean.in").read_text()
    check(directory, "PointerCode", scoped(pointer, "PointerCode"),
          ["PointerCode.title", "PointerCode.blocks", "PointerCode.resetSite", "PointerCode.world"])
    flow = Path(__file__).with_name("floor-flow.lean.in").read_text()
    check(directory, "FlowCode", scoped(flow, "FlowCode"),
          ["FlowCode.stores", "FlowCode.decrement", "FlowCode.dead",
           "FlowCode.code", "FlowCode.noRefill", "FlowCode.indirect", "FlowCode.save"])


def check_floor(directory):
    source = Path(__file__).with_name("floor-stop.lean.in").read_text()
    check(directory, "StopCode", scoped(source, "StopCode"),
          ["StopCode.floor", "StopCode.gap", "StopCode.audit", "StopCode.noRefill"])


def check_contact(directory):
    text = Path(__file__).with_name("global-contact.lean.in").read_text()
    route = Path(__file__).with_name("foot-route.lean.in").read_text()
    scroll = route[route.index("private def scrollPCs"):route.index("private def transitPCs")]
    text = text.replace("-- Insert scrollPCs here", scroll)
    selector = Path(__file__).with_name("selector-proof.lean.in").read_text()
    background = selector[selector.index("private def bgPCs"):selector.index("private theorem bgChecked")]
    text = text.replace("-- Insert bgPCs here", background)
    check(directory, "ContactCode", scoped(text, "ContactCode"),
          ["ContactCode.contactOptimal", "ContactCode.timedRooms",
           "ContactCode.uncovered", "ContactCode.earlierRooms", "ContactCode.retreat",
           "ContactCode.mediumOnly", "ContactCode.rapidDrift", "ContactCode.recorded",
           "ContactCode.eightClock", "ContactCode.secondSpan", "ContactCode.nextWindow",
           "ContactCode.windows", "ContactCode.rejectsWindow",
           "ContactCode.firstWall", "ContactCode.rejectsFirstWall",
           "ContactCode.padDispatch", "ContactCode.padRecovery", "ContactCode.rawRecovery",
           "ContactCode.padTrace", "ContactCode.padRelease", "ContactCode.padFirstWall",
           "ContactCode.surface", "ContactCode.replay", "ContactCode.segment", "ContactCode.replayApproach",
           "ContactCode.sites", "ContactCode.emptyFeet", "ContactCode.footEdge",
           "ContactCode.fallEdge", "ContactCode.floorOvershoot", "ContactCode.deepFloor",
           "ContactCode.settleCode", "ContactCode.landingHeight",
           "ContactCode.flightHeight", "ContactCode.cleanFloor",
           "ContactCode.floorEdge", "ContactCode.footPush", "ContactCode.wallPass",
           "ContactCode.transitWitness", "ContactCode.transit", "ContactCode.wallFields", "ContactCode.wallFirstWall", "ContactCode.wallRecovery",
           "ContactCode.recoveryBoundary",
           "ContactCode.rejectsRecorded", "ContactCode.rejectsSynthetic"], export=False)


def check_world(prg, directory):
    source = shared_image(check_warp.generate(prg), ["prg", "loopRom", "parserRom", "scrollRom",
                                                    "initRom", "spawnRom", "headerRom", "loadRom"])
    check(directory, "WorldCode", scoped(source, "WorldCode"),
          ["WorldCode.recordScan", "WorldCode.stallControl", "WorldCode.exitCode",
           "WorldCode.pipeCrosses", "WorldCode.pipeWaits", "WorldCode.pipeBuild",
           "WorldCode.PipeProof.pipePrice",
           "WorldCode.headAt", "WorldCode.headTrigger", "WorldCode.cpuHead", "WorldCode.headerPair",
           "WorldCode.startClear", "WorldCode.shortClear", "WorldCode.preparePair",
           "WorldCode.loadedPair", "WorldCode.finishPair", "WorldCode.loadedHead",
           "WorldCode.groupCode", "WorldCode.memberCode", "WorldCode.beforeFlag",
           "WorldCode.ordinarySafe", "WorldCode.ordinaryStep", "WorldCode.storeOptimal", "WorldCode.storeSound",
           "WorldCode.storeSearch", "WorldCode.storeClocks", "WorldCode.storePrices"])


def prove(prg, directory, *, contact_only=False):
    check_cartridge(prg, directory)
    check_world(prg, directory)
    check_movement(prg, directory)
    check_image(directory)
    check_layout(prg, directory)
    check_coins(directory)
    check(directory, "TimerCode", timer_source(prg), ["TimerCode.sites", "TimerCode.elapsed"])
    check_flow(prg, directory)
    check_floor(directory)
    check_contact(directory)
    if not contact_only:
        check_remaining(prg, directory)


def check_remaining(prg, directory):
    check(directory, "Markers", scoped(check_world_three.generate(prg), "Markers"),
          ["Markers.mazeCode", "Markers.mazePages"])
    check(directory, "CastleCode", scoped(check_castle_path.generate(prg), "CastleCode"),
          ["CastleCode.lateLatch", "CastleCode.sixthWaits", "CastleCode.injectedClear",
           "CastleCode.frontRecord", "CastleCode.restartGate", "CastleCode.noOrdinary",
           "CastleCode.ScreenCode.PipeTile.fifthStart", "CastleCode.ScreenCode.PipeTile.raisedEntry",
           "CastleCode.ScreenCode.PipeTile.wallMove",
           "CastleCode.ScreenCode.PipeTile.raisedFromWall",
           "CastleCode.ScreenCode.PipeTile.tileDispatch",
           "CastleCode.ScreenCode.PipeTile.siteHit",
           "CastleCode.ScreenCode.PipeTile.fromTile",
           "CastleCode.ScreenCode.PipeTile.raisedFromTile",
           "CastleCode.ScreenCode.PipeTile.shortFoot",
           "CastleCode.ScreenCode.PipeTile.bodyHit",
           "CastleCode.ScreenCode.PipeTile.touchBounds",
           "CastleCode.ScreenCode.PipeTile.raisedFromLanding",
           "CastleCode.raisedOther", "CastleCode.rewindRaised",
           "CastleCode.rewindTurn", "CastleCode.free_iff", "CastleCode.Critical.impossible"])
    floor = Path(__file__).with_name("raised-floor.lean.in").read_text().format(
        floor=list(prg[0x5d15:0x5d5e]), gate=list(prg[0x5ee8:0x5efa]), ret=prg[0x5f4a])
    check(directory, "FloorCode", floor, ["GlobalRun.Floor.landing", "GlobalRun.Floor.project"])
    left = Path(__file__).with_name("raised-left.lean.in").read_text().format(
        entry=list(prg[0x5d5e:0x5d76]))
    check(directory, "LeftCode", left, ["GlobalRun.Left.probes"])
    turns = Path(__file__).with_name("raised-turns.lean.in").read_text().format(
        selector=list(prg[0x351c:0x358c]), face=list(prg[0x335d:0x3366]),
        table=list(prg[0x3440:0x344a]), force=list(prg[0x35cc:0x3624]))
    check(directory, "TurnCode", turns,
          ["GlobalRun.Turns.gain", "GlobalRun.Turns.directed", "GlobalRun.Turns.release"])
    saved = Path(__file__).with_name("raised-saved.lean.in").read_text().format(
        dir=list(prg[0x3141:0x314f]), travel=list(prg[0x3f09:0x3f4d]), skip=list(prg[0x33ac:0x33b6]))
    check(directory, "SavedCode", saved,
          ["GlobalRun.Saved.displacement", "GlobalRun.Saved.update", "GlobalRun.Saved.Stroke.sound"])
    camera = Path(__file__).with_name("raised-camera.lean.in").read_text().format(
        clamp=list(prg[0x3000:0x304a]), flags=list(prg[0x71e3:0x7282]),
        relative=list(prg[0x712a:0x7180]), save=list(prg[0x6fc0:0x6fc6]),
        scroll=list(prg[0x2f93:0x2fe2]))
    check(directory, "CameraCode", camera,
          ["GlobalRun.Camera.advance", "GlobalRun.Camera.offset", "GlobalRun.Camera.visible", "GlobalRun.Camera.bound"])
    plant = Path(__file__).with_name("third-plant.lean.in").read_text().format(
        bounds=list(prg[0x567a:0x56d6]), erase=list(prg[0x4998:0x49b0]),
        pixel=list(prg[0x1bcb:0x1bd3]), place=list(prg[0x1904:0x1913]))
    check(directory, "PlantCode", plant,
          ["GlobalRun.Plant.free", "GlobalRun.Plant.vacantAt", "GlobalRun.Plant.opening",
           "GlobalRun.Plant.control"])
    fish = Path(__file__).with_name("third-queue.lean.in").read_text().format(
        decode=list(prg[0x159d:0x16e1]), advance=list(prg[0x1589:0x1595]),
        jump=list(prg[0xe04:0xe19]), queue=list(prg[0x1728:0x1740]),
        targets=list(prg[0x4ed5:0x4ee5]),
        take=list(prg[0x412f:0x4141]), objects=list(prg[0x23fc:0x246b]))
    check(directory, "FishCode", fish,
          ["GlobalRun.Fish.fall", "GlobalRun.Fish.result", "GlobalRun.Fish.single", "GlobalRun.Fish.last"])
    pipes = Path(__file__).with_name("third-pipes.lean.in").read_text().format(
        pipe=list(prg[0x18e5:0x194a]), init=list(prg[0x1baf:0x1bbb]),
        lookup=list(prg[0x1595:0x159d]), load=list(prg[0x1021:0x102a]),
        finish=list(prg[0x1573:0x157b]))
    check(directory, "PipeCode", pipes,
          ["GlobalRun.Pipe.fresh", "GlobalRun.Pipe.cached", "GlobalRun.Pipe.position",
           "GlobalRun.Pipe.safe", "GlobalRun.Pipe.accounting", "GlobalRun.Pipe.injected",
           "GlobalRun.Pipe.carriedExample", "GlobalRun.Pipe.three",
           "GlobalRun.Pipe.covered", "GlobalRun.Pipe.sampleLive"])
    third = Path(__file__).with_name("third-loop.lean.in").read_text()
    third = third.replace("@INITIAL@", str(list(prg[0x102a:0x102f])))
    third = third.replace("@BATCH@", str(list(prg[0x6e9:0x6f9])))
    third = third.replace("@LOOP@", str(list(prg[0x2ef6:0x2f10])))
    check(directory, "ThirdCode", third,
          ["GlobalRun.Third.noSetup", "GlobalRun.Third.timely", "GlobalRun.Third.issueColumn",
           "GlobalRun.Third.exampleTimed", "GlobalRun.Third.exampleEarly",
           "GlobalRun.Third.servedEarly", "GlobalRun.Third.fourthFree",
           "GlobalRun.Third.budget", "GlobalRun.Third.bypass",
           "GlobalRun.Third.blocked", "GlobalRun.Third.limit", "GlobalRun.Third.only"])
    check(directory, "FrenzyCode", frenzy_source(prg),
          ["FrenzyCode.tables", "FrenzyCode.guarded", "FrenzyCode.harmless", "FrenzyCode.blocked"])
    check(directory, "VacancyCode", vacancy_source(prg),
          ["VacancyCode.plants", "VacancyCode.idle", "VacancyCode.cooling",
           "VacancyCode.delay", "VacancyCode.fresh", "VacancyCode.sixthZero",
           "VacancyCode.ownerZero", "VacancyCode.newFlame", "VacancyCode.beforeFree",
           "VacancyCode.Last.stalls", "VacancyCode.Last.transferred",
           "VacancyCode.Last.empty", "VacancyCode.Last.excluded", "VacancyCode.noReload", "VacancyCode.afterFree", "VacancyCode.secondFree"])
    check(directory, "FlameCode", flame_source(prg),
          ["FlameCode.starts", "FlameCode.advance", "FlameCode.limits",
           "FlameCode.retained", "FlameCode.boundaries"])
    front = Path(__file__).with_name("front-spawn.lean.in").read_text()
    check(directory, "FrontCode", scoped(front, "FrontCode"),
          ["FrontCode.flame", "FrontCode.bowser", "FrontCode.tracked", "FrontCode.allocation",
           "FrontCode.selected", "FrontCode.project", "FrontCode.checked",
           "FrontCode.attainable", "FrontCode.equivalent"])
    global_run = "import ThirdCode\nimport CameraCode\nimport SavedCode\nimport LeftCode\nimport FloorCode\n"
    global_run += Path(__file__).with_name("global-run.lean.in").read_text()
    global_run += Path(__file__).with_name("raised-link.lean.in").read_text()
    global_run += Path(__file__).with_name("raised-run.lean.in").read_text()
    check(directory, "GlobalRun", global_run,
          ["GlobalRun.movement", "GlobalRun.viaLeft_eq", "GlobalRun.Sample.groundExample",
           "GlobalRun.Sample.climb", "GlobalRun.mappedOptimal",
           "GlobalRun.mappedLower", "GlobalRun.mappedInput",
           "GlobalRun.cells", "GlobalRun.raisedFromMap", "GlobalRun.Approach.late", "GlobalRun.window",
           "GlobalRun.raisedWork", "GlobalRun.chronological", "GlobalRun.chronologicalInput",
           "GlobalRun.correctedOptimal", "GlobalRun.correctedInputOptimal",
           "GlobalRun.allocatedInputOptimal",
           "GlobalRun.relaxedOptimal", "GlobalRun.relaxedInputOptimal",
           "GlobalRun.retryBound", "GlobalRun.noRetry",
           "GlobalRun.sameRoutes", "GlobalRun.axeOptimal", "GlobalRun.walk", "GlobalRun.inputOptimal"], export=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path, help="local NTSC .nes image or ZIP")
    parser.add_argument("--contact-only", action="store_true",
                        help="check world stores, 4-2 contact bounds and global split times")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        prove(read_rom(args.rom)[16:32784], Path(directory), contact_only=args.contact_only)


if __name__ == "__main__":
    main()
