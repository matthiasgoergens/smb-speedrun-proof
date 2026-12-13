"""Audit the numeric hypotheses of RetreatBump against check_landing_resets TSVs.

Each row of output is one prefix after an in-range retreat and an
immediate head collision. Keep prefixes outside the strip as controls.
The budget is local to the observed window, a necessary condition for
the global budget under the one-pixel cap. This is an exploratory check,
not a test of whether a branch is a contender.
"""

import argparse
import csv
from collections import Counter
from itertools import groupby
from pathlib import Path
import sys


def travel(k, speed):
    result = 0
    for _ in range(k):
        result += speed
        speed = min(1024, speed + 96)
    return result


def inspect(landing, suffix):
    first = suffix[0]
    speed = int(first["foot_vy"])
    if speed < 0 or int(first["offset"]) < 3072:
        raise ValueError(("unexpected head reversal", first))
    boundary = int(first["foot_y"]) - int(first["offset"]) + 4096
    limit = next(k for k in range(7) if travel(k, speed) >= 1024)
    linked = within = inside = True
    resets = streak = 0
    quiet = True
    previous = None
    for n, row in enumerate(suffix[:14], 1):
        streak = streak + 1 if int(row["vx1"]) > 0 else 0
        quiet &= streak < 4 or int(row["gain"]) <= 64
        inside &= bool(int(row["in_range"]))
        if row["foot_y"] == "-":
            linked = False
        elif previous is not None and linked:
            old = int(previous["foot_vy"])
            linked &= int(row["foot_y"]) >= int(previous["foot_y"]) + old
            linked &= int(row["foot_vy"]) >= min(1024, old + 96)
        previous = row
        if int(row["large"]):
            resets += 1
            within &= linked and int(row["foot_y"]) < boundary
        gain = int(row["x1"]) - int(landing["x1"])
        slip = 256*(n+1) - int(landing["gain"]) - gain
        envelope = gain <= 64*n + 192*resets
        ok = within and envelope and quiet and slip <= 927
        if within and resets > limit:
            raise ValueError(("vertical bound", row))
        if ok and (n > limit + 2 or gain > 256*limit + 128):
            raise ValueError(("horizontal bound", row))
        yield (landing["tick"], first["head"], speed, limit, n, gain,
               resets, slip, int(inside), int(within), int(quiet), int(envelope), int(ok))


def audit(path, tick):
    stats = Counter()
    with path.open() as stream:
        reader = csv.DictReader(stream, delimiter="\t")
        for key, group in groupby(reader, lambda r: (r["seed_base"], r["trial"])):
            rows = list(group)
            if [int(r["tick"]) for r in rows] != list(range(1, 25)):
                raise ValueError(("incomplete trace", key))
            stats["updates"] += len(rows)
            for i, row in enumerate(rows):
                if tick is not None and int(row["tick"]) != tick:
                    continue
                if not int(row["in_range"]) or not int(row["landing"]):
                    continue
                if int(row["gain"]) > -160 or int(row["vx1"]) > 0:
                    continue
                stats["retreats"] += 1
                suffix = rows[i+1:]
                if not suffix:
                    stats["censored"] += 1
                elif suffix[0]["head"] != "-":
                    stats["reversals"] += 1
                    for result in inspect(row, suffix):
                        stats["prefixes"] += 1
                        stats["eligible"] += result[-1]
                        print(path.name, *key, *result, sep="\t")
    if stats["updates"] != 1944:
        raise ValueError(("incomplete batch", path))
    print(path.name, dict(stats), file=sys.stderr)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="+")
    parser.add_argument("--tick", type=int, choices=range(1, 25))
    args = parser.parse_args()
    print("file seed trial landing head speed limit length gain resets slip inside within quiet envelope eligible".replace(" ", "\t"))
    for path in args.files:
        audit(path, args.tick)
