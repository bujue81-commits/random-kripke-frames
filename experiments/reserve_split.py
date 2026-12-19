"""Finite audit of the two-reserve hand classification, no probability tests."""
from collections import Counter
from functools import reduce
from operator import or_

from reserve_support import target
from reserve_critical import critical_target, columns


def feasible(mask):
    # Four pairs of bits, indexed by the subset of the two reserves.
    empty, first, second, both = [(mask >> (2*i)) & 3 for i in range(4)]
    return both == 3 and (first == second == 3 if empty else 3 in (first, second))


def add_small(labels, edges, size, r, small):
    # Append small pieces before the universal signature vertices.
    start = 2*size+1+r
    parts = frozenset(range(start, start+size))
    out = [row | parts for row in edges[:start]]
    out.extend(edges[0] | parts | columns(i, 2*size+1, r) for i in range(size))
    for row in edges[start:]:
        out.extend(row | columns(i, start, size) for i in range(1 << size))
    return labels[:start]+[small]*size+[0]*(len(out)-start-size), out


def build(mask, demand):
    empty, first, second, _ = [(mask >> (2*i)) & 3 for i in range(4)]
    if first == second == 3:
        if empty in (0, 3):
            return target(2, 2*demand, demand, upper=not empty)
        return critical_target(2, demand, 2*(empty-1), demand)
    big, small, pair = (4, 8, second) if first == 3 else (8, 4, first)
    if pair:
        r = demand
        size = 1 << r
        labels, edges = critical_target(1, r, 2*(pair-1), demand)
    else:
        r, size = 0, demand
        labels, edges = target(1, size, demand, upper=True)
    return add_small([big if x == 4 else x for x in labels], edges, size, r, small)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    masks = [m for m in range(256) if feasible(m)]
    assert len(masks) == 10
    for m in masks:
        expected = {(x, 12) for x in (1, 2, 4, 8)}
        expected.update((0, 1+2*i) for i in range(8) if m >> i & 1)
        for demand in (1, 2):
            labels, edges = build(m, demand)
            rows = Counter((x, reduce(or_, (labels[v] for v in e), 0))
                           for x, e in zip(labels, edges, strict=True))
            assert rows.keys() == expected
            assert all(n == 1 if x == 2 else n >= demand for (x, _), n in rows.items())
    print("256 masks, 10 predicted feasible. All 20 finite constructions passed.")
