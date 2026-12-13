"""Explore pairs of foot bands in the projected fast jump, without a map."""

from collections import Counter
from itertools import product
import sys


def phases(hold, offset):
    y, v = offset*256, -1280
    for tick in range(96):
        yield y, v
        y += v
        v += 40 if tick < hold else 144
        if v >= 1024 and v % 256 >= 128:
            v = 1024


def main():
    counts = Counter()
    print("hold offset start first_crossing reentry second_crossing reentry_speed")
    for hold, offset in product(range(1, 33), range(16)):
        states = list(phases(hold, offset))
        for start, (y, v) in enumerate(states[:80]):
            if v < 0 or y % 4096 < 1280:
                continue
            # Retain sixteen more updates to see both ends of the second band.
            steps = iter(range(start+1, len(states)))
            first = next(k for k in steps if states[k][0] % 4096 < 1280)
            reentry = next(k for k in steps if states[k][0] % 4096 >= 1280)
            second = next(k for k in steps if states[k][0] % 4096 < 1280)
            speed = states[reentry][1]
            print(hold, offset, start, first, reentry, second, speed)
            pair = first-start, second-reentry
            if pair[0] > 7 or pair[1] > 4 or speed < 512:
                raise ValueError((hold, offset, start, pair, speed))
            counts[pair] += 1
    print(sorted(counts.items()), file=sys.stderr)
    if not counts[1, 4] or not counts[7, 3]:
        raise ValueError("missing boundary observations")


if __name__ == "__main__":
    main()
