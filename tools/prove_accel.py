"""Kernel-check movement code using a locally supplied NTSC PRG."""

import argparse
import hashlib
from pathlib import Path
import subprocess
import tempfile

from replay import read_rom


PRG_DIGEST = "5374abb64cfb9b5d961856c60166cedc55859164cf2b8867730e144fa2bdd594"


def source(prg, *, skid=False, walls=False, rising=False, foot_route=False, gap=False, page_gate=False, drift_entry=False, reset=False):
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")
    if gap:
        pages = [int.from_bytes(prg[i:i+256], "little") for i in range(0, len(prg), 256)]
        return Path(__file__).with_name("gap.lean.in").read_text().replace("__PAGES__", str(pages))
    # Literal table entries avoid expensive array reduction on indexed reads.
    lookup = [
        f"if pc = {addr} then {prg[addr - 0x8000]} else"
        for addr in range(0xB440, 0xB450)
    ]
    for start, end in ((0xB51C, 0xB5CC), (0xB5CC, 0xB624), (0xB0E9, 0xB141), (0xB141, 0xB14F),
                       (0xB329, 0xB35A), (0xB450, 0xB51C), (0xB424, 0xB440),
                       (0xBF09, 0xBF63), (0xBFAD, 0xBFB4), (0xBFD7, 0xC047), (0xB35D, 0xB369), (0xB36D, 0xB3C7), (0xDF4B, 0xDF8F),
                       (0xDC64, 0xDE03), (0x9BDD, 0x9BF6), (0xDEBD, 0xDF4B),
                       (0xDF8F, 0xDFB9), (0xE3AD, 0xE432),
                       (0xBCED, 0xBE70), (0x8E04, 0x8E19), (0x863F, 0x8643),
                       (0x8A4D, 0x8B08), (0x8EF4, 0x8F97), (0xB91E, 0xB949),
                       (0xBB38, 0xBB96), (0xBBF8, 0xBC85), (0xDE05, 0xDE25), (0x9071, 0x907D),
                       (0x8080, 0x8082), (0x80C6, 0x80DE),
                       (0xAF6F, 0xAF93), (0x92B0, 0x92F7), (0x89E1, 0x8A39),
                       (0x8808, 0x89C3), (0x93FC, 0x9BF6), (0xC787, 0xC7DF),
                       (0xAF93, 0xB04A), (0xB14F, 0xB15D), (0xE29C, 0xE2DE),
                       (0xF12A, 0xF282)):
        code = list(prg[start - 0x8000:end - 0x8000])
        lookup.append(f"if {start} ≤ pc ∧ pc < {end} then (#{code} : Array Nat)[pc-{start}]! else")
    lookup.append("unextracted pc")  # Stuck in kernel reduction, including data reads.
    template = Path(__file__).with_name("selector-proof.lean.in").read_text()
    movement, marker, rest = template.partition("theorem padBlock")
    if not marker:
        raise ValueError("missing end of movement proofs")
    if reset:
        prefix = movement[movement.index("open Speedrun.Selector"):movement.index("private theorem indexChecked")]
        route = Path(__file__).with_name("foot-route.lean.in").read_text()
        scroll = route[route.index("private def scrollPCs"):route.index("private def transitPCs")]
        selectors = movement[movement.index("-- Reduce concrete instructions"):]
        proof = Path(__file__).with_name("reset.lean.in").read_text()
        return ("import Lean\nimport Speedrun.LaunchBlock\nimport Speedrun.RecoveryCPU\n"
                "import Speedrun.RapidReset\n"
                + prefix + selectors + scroll + proof).replace(
            "__ROM__", "\n  ".join(lookup))
    wall_proofs = Path(__file__).with_name("walls.lean.in").read_text()
    pages = [int.from_bytes(prg[i:i+256], "little") for i in range(0, len(prg), 256)]
    wall_proofs = wall_proofs.replace("__MASK_PAGES__", str(pages))
    rising_proofs = Path(__file__).with_name("rising.lean.in").read_text()
    rising_proofs = rising_proofs.replace("__GAP_PAGES__", str(pages))
    foot_proofs = Path(__file__).with_name("foot-route.lean.in").read_text()
    page_proofs = Path(__file__).with_name("page-gate.lean.in").read_text()
    drift_proofs = Path(__file__).with_name("drift-entry.lean.in").read_text()
    if drift_entry:
        prefix = movement[:movement.index("theorem jumpTree")]
        return (prefix + "open Speedrun.Warps.Skid\n" + drift_proofs).replace(
            "__ROM__", "\n  ".join(lookup))
    if page_gate:
        prefix = movement[:movement.index("theorem jumpTree")]
        gravity = foot_proofs[foot_proofs.index("theorem playerGravity"):foot_proofs.index("theorem historyBounds")]
        return (prefix + "open Speedrun.Warps.Skid\n" + gravity + page_proofs).replace(
            "__ROM__", "\n  ".join(lookup))
    foot_proofs += "\n" + page_proofs + "\n" + drift_proofs
    rising_proofs = foot_proofs + "\n" + ("" if foot_route else rising_proofs)
    if rising or foot_route:
        prefix = movement[:movement.index("private theorem setupCode")]
        return (prefix + "open Speedrun.Warps.Skid\n" + rising_proofs).replace(
            "__ROM__", "\n  ".join(lookup))
    if walls:
        template = movement[:movement.index("private theorem setupCode")] + wall_proofs
    else:
        skid_proofs = Path(__file__).with_name("skid.lean.in").read_text()
        template = movement + wall_proofs + skid_proofs.replace("__RISING__", rising_proofs)
    if not skid and not walls:
        template += "\n" + marker + rest
    return template.replace("__ROM__", "\n  ".join(lookup))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    scope = parser.add_mutually_exclusive_group()
    scope.add_argument("--reset", action="store_true",
                       help="check both third moves and wall preservation after a slow second move")
    scope.add_argument("--drift-entry", action="store_true",
                       help="check empty probes at the wall crossing and above the top surface")
    scope.add_argument("--page-gate", action="store_true",
                       help="check the vertical page gate and uncapped height bound")
    scope.add_argument("--gap", action="store_true",
                       help="audit direct writes between movement updates")
    scope.add_argument("--foot-route", action="store_true",
                       help="check direct foot paths through the wall return")
    scope.add_argument("--rising", action="store_true",
                       help="check the 4-2 rising correction and left probes only")
    scope.add_argument("--walls", action="store_true",
                       help="check the 4-2 drift landing and first two recovery wall contacts")
    scope.add_argument("--skid", action="store_true",
                       help="check the 4-2 skid proof and its movement dependencies only")
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:16 + 32768]
    with tempfile.TemporaryDirectory(prefix="smb-selector-") as directory:
        path = Path(directory) / "SelectorProof.lean"
        path.write_text(source(prg, skid=args.skid, walls=args.walls, rising=args.rising,
                               foot_route=args.foot_route, gap=args.gap, page_gate=args.page_gate,
                               drift_entry=args.drift_entry, reset=args.reset))
        result = subprocess.run(
            ["nice", "ionice", "-c", "3", "lake", "env", "lean", str(path)],
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        print(result.stdout, end="")
        result.check_returncode()
        page_checks = ("pageCode", "noPageWrap", "uncappedHeight", "playerGravity")
        drift_checks = ("entryClear", "highSideCode", "cornerCode")
        foot_checks = page_checks + drift_checks + ("groundGraph", "groundAligned", "springGate", "releaseMode", "modePathCode", "offsetCode", "releaseChecks", "footRoute", "bothFeet", "directFoot", "signIndex", "depthIndex",
                       "airCode", "historyBounds", "historyCap", "airHistory", "toFeet", "pageToGate", "dispatchAir", "airPad", "fromPad")
        rise_checks = foot_checks + ("forceCode", "coinExit", "coinGate", "noArc", "noFieldArc", "footGate", "requiredSideCorrection", "columnCode", "noClearRise",
                       "pushEntry", "wallEntry", "shortPush", "entryFeet", "stripCode",
                       "rapidWindow", "selectedRate", "selectedDryRate", "heightWindow", "heightBoundary", "rapidSeries", "linkedFootWindow",
                       "airborneWindow", "postMovementWindow", "padWindow", "gapWindow")
        required = rise_checks + ("feetCode", "pickupCode", "height200", "ceilingCode", "floorCode", "gravityCode", "coast469", "sideCode", "fourPixelSchedule", "excludeFourPixels", "groundCrossing", "exclude199Release", "hotMoves", "sevenMoves",
                    "fiveMoves", "matchedRelease", "driftBound",
                    "excludeHappy212", "motionRecovery", "leftPush", "directionBlock", "scrollWitness",
                    "bumpSlot", "bumpStopped", "jumpCode", "skidJump", "skidSplit",
                    "bandCode", "clearFeet", "footBoundary", "rejectEightExample", "approachDeadlines", "boundFirstWall", "excludeLinkedWall", "excludeSecondWall", "secondSpeed", "flightRooms", "snapCode", "topCode", "excludeTopBand", "excludeTopTerminal", "lowerHeadCode", "clearCode", "topGeometry", "lastProbeHeight", "excludeTopInterruption", "pairedRooms", "dropRooms")
        if args.reset:
            required = ("animation", "selector", "directionBlock", "motionRecovery", "wallRemainder",
                        "resetGround", "resetAir")
        elif args.drift_entry:
            required = drift_checks
        elif args.page_gate:
            required = page_checks
        elif args.gap:
            if "'gapAudit' does not depend on any axioms" not in result.stdout.splitlines():
                raise ValueError("unexpected gap audit axioms")
            if "'pageAudit' does not depend on any axioms" not in result.stdout.splitlines():
                raise ValueError("unexpected page audit axioms")
            if "'springAudit' does not depend on any axioms" not in result.stdout.splitlines():
                raise ValueError("unexpected spring audit axioms")
            required = ("gapSites", "gapContacts", "pageNext", "springWrites")
        elif args.foot_route:
            required = foot_checks + ("impedeBlock",)
        elif args.rising:
            required = rise_checks + ("jumpTree", "motionRecovery", "impedeBlock")
        elif args.walls:
            required = ("motionRecovery", "impedeBlock", "bandCode", "clearFeet", "footBoundary", "rejectEightExample", "approachDeadlines", "boundFirstWall", "excludeLinkedWall", "excludeSecondWall", "secondSpeed", "flightRooms", "snapCode", "topCode", "excludeTopBand", "excludeTopTerminal", "lowerHeadCode", "clearCode", "topGeometry", "lastProbeHeight", "excludeTopInterruption")
        elif not args.skid:
            required += (
                "animation", "selector", "automaticPipe", "animationModel", "selectorModel",
                "padBlock", "jumpGate", "crouchBlock",
                "selectorChain", "directionModel", "jumpTree", "launchModel", "landing",
                "frictionBlock", "frictionModel", "moveEntry", "moveBodyProof",
                "moveModel", "motionCalls", "motionCap", "motionOpening",
                "impedeBlock", "impedePosition", "correctedCap", "backgroundSafe", "backgroundCap",
                "helperPreserves", "ordinaryCap", "headDispatch", "blockPreserves", "blockCap", "bufferPointer", "bufferOffset", "footProbe", "pipeTests", "areaPointer",
                "indexCap", "slotPreserved", "pageCleared", "indexedPipe", "scorePipe",
                "graphicsBudget", "graphicsPipe", "queueReset", "areaStreak", "paletteCursor",
                "parserHelpers", "warpMeter", "queueInvariant", "queuePipe")
        if not (args.reset or args.rising or args.foot_route or args.gap or args.page_gate or args.drift_entry) and "'maskAudit' does not depend on any axioms" not in result.stdout.splitlines():
            raise ValueError("missing or unexpected axiom report for maskAudit")
        for name in required:
            expected = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if expected not in result.stdout.splitlines():
                raise ValueError(f"missing or unexpected axiom report for {name}")


if __name__ == "__main__":
    main()
