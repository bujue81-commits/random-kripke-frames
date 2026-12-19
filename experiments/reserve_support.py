"""Finite targets for the reserve construction. No probability claims.

Every vertex sees every bulk vertex. Store only the arrows to the mark,
the core pieces and the reserve pieces, with one entry per actual vertex.
"""
from collections import Counter
from itertools import combinations, permutations
from math import comb
from operator import or_
from functools import reduce

CORE, MARK = 1, 2


def support(d):
    """Rows are pairs (membership mask, hit mask)."""
    reserve = ((1 << d) - 1) << 2
    return ({(bit, reserve) for bit in [CORE, MARK, *(4 << i for i in range(d))]}
            | {(0, CORE | mark | (hits << 2))
               for mark in (0, MARK) for hits in range(1 << d)})


def target(d, pieces, copies, *, upper=False):
    assert d >= 1 and pieces >= 1 and pieces % d == 0 and copies >= 1
    # The first 2L vertices split the core and reserve respectively.
    # The unique mark follows. All other vertices are bulk vertices.
    mark = 2*pieces
    labels = [CORE]*pieces + [4 << (i % d) for i in range(pieces)] + [MARK]
    reserve = frozenset(range(pieces, mark))
    edges = [reserve] * len(labels)
    groups = frozenset(range(mark))
    for count in range(pieces+1-int(upper)):
        for omitted in combinations(range(mark), count):
            seen = groups.difference(omitted)
            if not any(i < pieces for i in seen):
                continue
            for hits in (seen, seen | {mark}):
                edges.extend([hits] * copies)
                labels.extend([0] * copies)
    return labels, edges


def check(d, pieces, copies):
    labels, edges = target(d, pieces, copies)
    bulk = 2*pieces+1
    expected = bulk + 2*copies*(sum(comb(2*pieces, i) for i in range(pieces+1))-1)
    assert len(labels) == len(edges) == expected
    assert set(labels[bulk:]) == {0}
    assert frozenset(range(bulk)) in edges[bulk:]  # two-way centre
    rows = Counter((label, reduce(or_, (labels[v] for v in row), 0))
                   for label, row in zip(labels, edges, strict=True))
    assert rows.keys() == support(d)
    for (own, _), multiplicity in rows.items():
        if own == MARK:
            assert multiplicity == 1
        elif own == 0:
            assert multiplicity >= copies
        else:
            assert multiplicity >= pieces // d
    assert len({(labels[v], edges[v]) for v in range(len(labels)) if v >= bulk}) == (
        expected - bulk) // copies
    return len(labels)


def three_test_audit():
    labels, edges = target(1, 1, 1)
    assert labels == [1, 4, 2, 0, 0, 0, 0]
    # Independently list the seven successor sets, including all bulk hits.
    full = {frozenset(row | {3, 4, 5, 6}) for row in edges}
    assert full == {frozenset({3, 4, 5, 6} | old)
                    for old in ({1}, {0}, {0, 1}, {0, 2}, {0, 1, 2})}
    def rename(mask, perm):
        return sum(1 << perm[i] for i in range(3) if mask & (1 << i))
    variants = set()
    for perm in permutations(range(3)):
        rows = frozenset((rename(a, perm), rename(b, perm)) for a, b in support(1))
        variants.add(rows)
        assert len({a for a, _ in rows}) == 4
        hits = {b for _, b in rows}
        assert any(a & ~b and b & ~a for a, b in combinations(hits, 2))
        assert all(len({b & ~(1 << i) for b in hits}) < len(hits) for i in range(3))
    assert len(variants) == 6


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    three_test_audit()
    sizes = [check(d, pieces, copies)
             for pieces in range(1, 7) for d in range(1, pieces+1) if pieces % d == 0
             for copies in (1, 2, 3)]
    print("Seven-point target and all six test renamings passed.")
    print(f"Checked {len(sizes)} targets of orders {min(sizes)} through {max(sizes)}.")
