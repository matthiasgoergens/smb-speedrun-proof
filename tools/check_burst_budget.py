"""Check the relaxed 4-2 burst budget with integer dynamic programming.

Each line reports the minimum slip in subpixels and an attaining path.
The path gives the initial face, then face, retained speed and advance.
A speed of 255 indicates a reset. These are arithmetic witnesses only.
"""


def acceleration(v, face, new_face):
    if 256 <= v < 6400:
        if face == "R":
            return 228
        if new_face == "L":
            return 416
    return 456


def advance(states, weak_reset, brake):
    # States are keyed by (speed, face, has_overspeed). At identical keys,
    # every continuation remains available to the path furthest right.
    result = {}
    eligible = {}

    def add(record, speed, face, fast, move):
        distance, path = record
        key = speed, face, fast or move > 256
        if key not in result or distance + move > result[key][0]:
            result[key] = distance + move, path + ((face, speed, move),)

    for (v, face, fast), record in states.items():
        for new_face in "LR":
            limit = v + acceleration(v, face, new_face)
            # For a reset the largest allowed raw speed maximises advance.
            # Below 256 the speed 255 dominates all slower starting speeds.
            move = 256 if v < 2816 else max(0, 16*(limit//256) - 256)
            if weak_reset:
                move = max(256, move)
            add(record, 255, new_face, fast, move)
            # A burst cannot brake into a low positive speed in one move.
            floor = 2816 if brake and v >= 4352 else 256
            bucket = eligible.setdefault((new_face, fast, floor), {})
            if limit not in bucket or record[0] > bucket[limit][0]:
                bucket[limit] = record

    # Any retained w in [floor, limit] is legal. A descending scan keeps
    # the best predecessor over all limits >= w, visiting every integer w.
    for (face, fast, floor), bucket in eligible.items():
        best = None
        for w in range(max(bucket), floor-1, -1):
            if w in bucket and (best is None or bucket[w][0] > best[0]):
                best = bucket[w]
            add(best, w, face, fast, 16*(w//256))
    return result


def sweep(name, *, weak_reset=False, end_slow=True, push=False, brake=False):
    states = {(255, f, False): (0, ((f, 255, 0),)) for f in "LR"}
    failures = []
    for n in range(1, 16):
        if push:
            # The final forward correction needs low incoming speed.
            best = max(((d+256, path + (("R", 255, 256),))
                        for (v, _, fast), (d, path) in states.items()
                        if fast and v < 2816), default=None)
        states = advance(states, weak_reset, brake)
        if not push:
            best = max((record for (v, _, fast), record in states.items()
                        if fast and (not end_slow or v == 255)), default=None)
        budget = min(1231 if push else 1023, 6048 - 384*n)
        if push and brake and n == 12 and best is None:
            raise ValueError("missing twelve-move witness")
        if best is None:
            print(name, n, budget, "-", "unreachable", "-")
            continue
        distance, path = best
        slip = 256*n - distance
        ok = slip > budget
        if push and brake and n == 12 and slip != 1232:
            raise ValueError(("unexpected twelve-move loss", slip))
        if not ok:
            failures.append(n)
        print(name, n, budget, slip, "excluded" if ok else "survives",
              "/".join(f"{face},{v},{dx}" for face, v, dx in path))
    return failures


def main():
    print("model n budget min_slip outcome path")
    actual = sweep("reset")
    weak = sweep("weak_reset", weak_reset=True)
    free = sweep("open_end", end_slow=False)
    pushed = sweep("push", push=True, brake=True)
    unbraked = sweep("no_brake", push=True)
    if pushed or 12 not in unbraked:
        raise ValueError(("unexpected release lengths", pushed, unbraked))
    if actual or not weak or not free:
        raise ValueError(("unexpected surviving lengths", actual, weak, free))


if __name__ == "__main__":
    main()
