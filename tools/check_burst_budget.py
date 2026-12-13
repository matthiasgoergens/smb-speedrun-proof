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


def advance(states, weak_reset):
    # States are keyed by (speed, face, has_overspeed). At identical keys,
    # every continuation remains available to the path furthest right.
    result = {}
    eligible = {(face, fast): {} for face in "LR" for fast in (False, True)}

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
            bucket = eligible[new_face, fast]
            if limit not in bucket or record[0] > bucket[limit][0]:
                bucket[limit] = record

    # Any retained w in [256, limit] is legal. A descending scan keeps
    # the best predecessor over all limits >= w, visiting every integer w.
    for (face, fast), bucket in eligible.items():
        best = None
        for w in range(max(bucket, default=255), 255, -1):
            if w in bucket and (best is None or bucket[w][0] > best[0]):
                best = bucket[w]
            add(best, w, face, fast, 16*(w//256))
    return result


def sweep(name, *, weak_reset=False, end_slow=True):
    states = {(255, f, False): (0, ((f, 255, 0),)) for f in "LR"}
    failures = []
    for n in range(1, 16):
        states = advance(states, weak_reset)
        best = max((record for (v, _, fast), record in states.items()
                    if fast and (not end_slow or v == 255)), default=None)
        budget = 6048 - 384*n
        if best is None:
            print(name, n, budget, "-", "unreachable", "-")
            continue
        distance, path = best
        slip = 256*n - distance
        ok = slip >= 1024 or slip > budget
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
    if actual or not weak or not free:
        raise ValueError(("unexpected surviving lengths", actual, weak, free))


if __name__ == "__main__":
    main()
