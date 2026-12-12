"""Check World 1-1 route clocks after inserting neutral NTSC movie frames."""

import argparse
from collections import Counter
import json
from pathlib import Path
import tempfile

from replay import RAM_FIELDS, read_movie, read_rom, replay


START = 194
FOLLOW_THROUGH = 2400
BASELINES = {
    # Surface exit, bonus start, bonus exit, last start, pole, task 2, arm, phase, load.
    "HappyLee": (562, 653, 764, 1046, 1286, 1412, 1815, 20, 1942),
    "Maru": (564, 655, 766, 1048, 1291, 1417, 1819, 16, 1942),
}
TIMER_DIGITS = {"timer_h": 0x07F8, "timer_t": 0x07F9, "timer_o": 0x07FA}


def display(row):
    return 100 * row["timer_h"] + 10 * row["timer_t"] + row["timer_o"]


def playing(row):
    return (row["mode"], row["world"], row["level"]) == (1, 0, 0)


def movement(row):
    return playing(row) and row["mode_task"] == 3 and row["engine_subroutine"] == 8


def find(trace, start, match, allowed):
    """Return the first matched frame, or the last observed frame and a reason."""
    for frame in range(start, len(trace)):
        row = trace[frame]
        if match(row):
            return frame, frame, None
        if not allowed(row):
            scope = (row["mode"], row["mode_task"], row["world"], row["level"],
                     row["engine_subroutine"], row["star_flag_task"])
            return None, frame, f"unexpected state {scope} on frame {frame}"
    return None, len(trace) - 1, "end of observation"


def inspect(trace):
    result = {
        "movement": [], "transitions": [], "pole_timer": None, "pole_to_task2": None,
        "task2": None, "arm": None, "arm_phase": None, "load": None,
        "stall_frames": [], "incomplete": None, "anomalies": [],
    }
    anomalies = result["anomalies"]
    if len(trace) <= START or not movement(trace[START]) or movement(trace[START - 1]):
        raise ValueError(f"expected the opening engine-8 transition at frame {START}")

    start = START
    last = START
    for name, exit_codes, transition in (
        ("surface", (3,), 91), ("bonus", (2,), 282), ("final", (4, 5), None),
    ):
        end, last, problem = find(
            trace, start + 1,
            lambda row: playing(row) and row["mode_task"] == 3
            and row["engine_subroutine"] in exit_codes,
            movement,
        )
        before, first = display(trace[start - 1]), display(trace[start])
        carried = 401 if not result["movement"] else result["movement"][-1]["timer_exit"]
        if before != carried:
            anomalies.append({"check": "timer carry", "segment": name, "frame": start,
                              "observed": before, "expected": carried})
        segment = {
            "name": name, "start": start, "exit": end, "length": None,
            "timer_before": before, "timer_start": first, "timer_exit": None,
            "drops_after_start": None, "expected_drops_after_start": None,
        }
        result["movement"].append(segment)
        if before - first != 1:
            anomalies.append({"check": "start timer", "segment": name, "frame": start,
                              "before": before, "after": first})
        # Include the movement portion of incomplete attempts. The transition
        # tick itself no longer runs the stage timer.
        stop = end if end is not None else last + int(movement(trace[last]))
        for frame in range(start, stop):
            expected = first - (frame - start) // 24
            if display(trace[frame]) != expected:
                anomalies.append({"check": "timer cadence", "frame": frame,
                                  "observed": display(trace[frame]), "expected": expected})
        if end is None:
            result["incomplete"] = f"{name} movement: {problem}"
            break
        length = end - start
        final = display(trace[end])
        drops = [display(trace[f - 1]) - display(trace[f]) for f in range(start + 1, end + 1)]
        expected = (length - 1) // 24
        segment.update(length=length, timer_exit=final, drops_after_start=sum(drops),
                       expected_drops_after_start=expected)
        if any(drop not in (0, 1) for drop in drops) or sum(drops) != expected:
            anomalies.append({"check": "movement timer", "segment": name, "frame": end,
                              "observed": sum(drops), "expected": expected})

        if transition is None:
            result["pole_timer"] = final
            inspect_flag(trace, end, result)
            last = result.pop("observed_until")
            break

        start, last, problem = find(
            trace, end + 1, movement,
            lambda row: playing(row) and row["engine_subroutine"] in (*exit_codes, 0, 7),
        )
        duration = None if start is None else start - end
        result["transitions"].append(
            {"after": name, "entry": end, "next_start": start, "length": duration,
             "expected": transition}
        )
        if start is None:
            result["incomplete"] = f"{name} transition: {problem}"
            break
        if duration != transition:
            anomalies.append({"check": "transition duration", "segment": name,
                              "frame": start, "observed": duration, "expected": transition})

    stalls = result["stall_frames"]
    for frame in range(START, last + 1):
        phase = trace[frame]["interval_timer"]
        if frame > START and phase == trace[frame - 1]["interval_timer"]:
            stalls.append(frame)
        expected = (195 + len(stalls) - frame) % 21
        if phase != expected:
            anomalies.append({"check": "phase", "frame": frame,
                              "observed": phase, "expected": expected})
    result["observed_until"] = last
    if result["load"] is not None:
        arm = result["arm"]
        expected_arm = result["task2"] + result["pole_timer"] + 33
        if arm < expected_arm:
            anomalies.append({"check": "conversion duration", "earliest": expected_arm,
                              "observed": arm})
        earliest = arm + result["arm_phase"] + 107
        if result["load"] < earliest:
            anomalies.append({"check": "flag delay", "earliest": earliest,
                              "observed": result["load"]})
        # Only the two known transition stalls are charged in this experiment.
        expected_stalls = [tr["entry"] + count + 2 for tr, count in
                           zip(result["transitions"], (48, 160))]
        if stalls != expected_stalls:
            anomalies.append({"check": "stall locations", "expected": expected_stalls,
                              "observed": stalls})
    return result


def inspect_flag(trace, pole, result):
    def flag(row):
        return playing(row) and row["mode_task"] == 3 and row["engine_subroutine"] in (4, 5)

    search = pole + 1
    for name, predicate in (
        ("task2", lambda row: flag(row) and row["star_flag_task"] == 2),
        ("arm", lambda row: flag(row) and row["star_flag_task"] == 4
         and row["enemy_interval_0"] == 6),
        ("load", lambda row: (row["mode"], row["world"], row["level"]) == (1, 0, 1)),
    ):
        frame, last, problem = find(trace, search, predicate, flag)
        result["observed_until"] = last
        if frame is None:
            result["incomplete"] = f"{name}: {problem}"
            break
        result[name] = frame
        search = frame + 1
        if name == "task2":
            result["pole_to_task2"] = frame - pole
        if name == "arm":
            result["arm_phase"] = trace[frame]["interval_timer"]


def baseline_signature(result):
    segments, transitions = result["movement"], result["transitions"]
    if len(segments) != 3 or len(transitions) != 2:
        return None
    return (
        segments[0]["exit"], transitions[0]["next_start"],
        segments[1]["exit"], transitions[1]["next_start"], segments[2]["exit"],
        result["task2"], result["arm"], result["arm_phase"], result["load"],
    )


def measure(core, rom_path, rom, inputs):
    # Pad list indexing is zero-based. Prefix the output so trace[n] is tick n.
    samples = replay(core, rom_path, rom, inputs[:FOLLOW_THROUGH])
    return [None, *(dict(zip(RAM_FIELDS, sample)) for sample in samples)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, required=True)
    parser.add_argument("--rom", type=Path, required=True)
    parser.add_argument("--happylee", type=Path, required=True)
    parser.add_argument("--maru", type=Path, required=True)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    RAM_FIELDS.update(TIMER_DIGITS)
    totals = Counter()
    with tempfile.TemporaryDirectory(prefix="smb-route-clock-") as directory:
        rom_path = Path(directory) / "game.nes"
        rom_path.write_bytes(rom)
        for name, path in (("HappyLee", args.happylee), ("Maru", args.maru)):
            movie = read_movie(path, rom)
            if any(left or right for left, right in movie[:2]):
                parser.error(f"{name}: first two movie rows must be neutral")
            inputs = movie[2:]
            if len(inputs) < FOLLOW_THROUGH:
                parser.error(f"{name}: movie must cover {FOLLOW_THROUGH} aligned frames")
            baseline = measure(args.core, rom_path, rom, inputs)
            try:
                result = inspect(baseline)
            except ValueError as error:
                parser.exit(1, f"{name} baseline alignment failed: {error}\n")
            signature = baseline_signature(result)
            print(json.dumps({"movie": name, "fork": None, "delay": 0, **result}), flush=True)
            if signature != BASELINES[name] or result["anomalies"] or result["incomplete"]:
                parser.exit(1, f"{name} baseline alignment failed: {signature}\n")
            totals["baseline"] += 1

            for fork in (START, signature[1], signature[3]):
                for delay in range(1, 25):
                    variant = inputs[:fork] + [(0, 0)] * delay + inputs[fork:]
                    trace = measure(args.core, rom_path, rom, variant)
                    if trace[:fork + 1] != baseline[:fork + 1]:
                        parser.exit(1, f"{name} fork {fork}: replay diverged before insertion\n")
                    result = inspect(trace)
                    print(json.dumps({"movie": name, "fork": fork, "delay": delay, **result}))
                    totals["variant"] += 1
                    totals["incomplete" if result["incomplete"] else "complete"] += 1
                    totals["variants_with_anomalies"] += bool(result["anomalies"])
                    totals["completed_movement"] += sum(
                        segment["exit"] is not None for segment in result["movement"]
                    )
                    totals["completed_transitions"] += sum(
                        segment["next_start"] is not None for segment in result["transitions"]
                    )
                    totals.update(f"anomaly_{item['check']}" for item in result["anomalies"])
    print(json.dumps({"summary": dict(totals)}), flush=True)
    if totals["variants_with_anomalies"]:
        parser.exit(1, "one or more timing hypotheses failed\n")


if __name__ == "__main__":
    main()
