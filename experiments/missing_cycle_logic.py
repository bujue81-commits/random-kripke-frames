"""Finite regression tests for the missing-cycle axiomatizability draft.

Types are computed from actual successor sets. Two frames are refined together
so their type identifiers are comparable. No random samples or approximations.
"""
from collections import Counter
from itertools import product


def cycle(m):
    all_points = frozenset(range(m + 1))
    return tuple(all_points - {(i + 1) % m} for i in range(m)) + (all_points,)


def restore(frame, i):
    rows = list(frame)
    rows[(i - 1) % (len(rows) - 1)] |= {i}
    return tuple(rows)


def adjoin(frame, i):
    z = len(frame)
    return tuple(row | {z} for row in frame) + (frozenset(range(z + 1)) - {i},)


def colourings(n, q, prefix=(0,)):
    """One valuation per partition up to a permutation of the q colours."""
    if len(prefix) == n:
        yield prefix
        return
    for a in range(min(q, max(prefix) + 2)):
        yield from colourings(n, q, prefix + (a,))


def refine(frames, types):
    codes = {}
    result = []
    for frame, labels in zip(frames, types, strict=True):
        global_types = frozenset(labels)
        updated = []
        for x, row in enumerate(frame):
            reached = frozenset(labels[y] for y in row)
            key = (labels[x], reached, global_types)
            updated.append(codes.setdefault(key, len(codes)))
        result.append(tuple(updated))
    return result


def check_transfers(m, colours):
    frame = cycle(m)
    frames = [frame]
    types = [colours]
    for i in range(m):
        frames.extend([restore(frame, i), adjoin(frame, i)])
        types.extend([colours, colours + (colours[-1],)])
    # If depth h is the first time i is unique, the restored edge becomes
    # visible at depth h+1. Adding z instead must preserve old types through h+1.
    first_unique = [None] * m
    q = len(set(colours))
    transfers = 0
    for h in range(m + 2):
        base = types[0]
        counts = Counter(base)
        single = [i for i in range(m) if counts[base[i]] == 1]
        assert len(single) <= (h + 1)*(q - 1)
        for i in single:
            if first_unique[i] is None:
                first_unique[i] = h
        for i, threshold in enumerate(first_unique):
            path, extra = types[2*i + 1:2*i + 3]
            assert (path == base) == (threshold is None or h <= threshold)
            if h == 1:
                assert all(path[j] == base[j] for j in range(m+1)
                           if j != (i-1) % m)
            if threshold is None or h <= threshold + 1:
                assert extra[:-1] == base
                transfers += 1
            if threshold is None or h <= threshold:
                assert extra[-1] == base[-1]
                transfers += 1
        if h < m + 1:
            types = refine(frames, types)
    return transfers


def check_naming(m, v, d):
    """Evaluate the proposed Boolean names and iterated negated diamonds."""
    assert m <= (d-1)*((1 << v)-1)
    frame = cycle(m)
    colours = [0]*(m + 1)
    intervals = [range(start, min(start + d - 1, m))
                 for start in range(0, m, d - 1)]
    for colour, group in enumerate(intervals, 1):
        colours[group[-1]] = colour
    assert max(colours) < 1 << v
    named = set()
    for group in intervals:
        current = {x for x, a in enumerate(colours) if a == colours[group[-1]]}
        for depth, x in enumerate(reversed(group)):
            assert current == {x} and depth <= d-2
            named.update(current)
            current = {j for j, row in enumerate(frame) if not row & current}
    assert set(range(m+1))-named == {m}


def main():
    tests = comparisons = names = 0
    by_size = []
    for m in range(2, 8):
        count = 0
        for colours in colourings(m + 1, 4):
            comparisons += check_transfers(m, colours)
            count += 1
        by_size.append(count)
        tests += count
    assert by_size == [5, 15, 51, 187, 715, 2795]
    for m, v in product(range(2, 101), range(1, 8)):
        q = 1 << v
        d = 1 + (m + q - 2)//(q - 1)
        assert (d - 2)*(q - 1) < m <= (d - 1)*(q - 1)
        check_naming(m, v, d)
        names += 1
    print(f"{tests} colour partitions, {comparisons} added-point equality checks")
    print(f"{names} naming constructions at the predicted least universal depth")


if __name__ == "__main__":
    main()
