"""Exact-support decision and finite checks for RESERVE_MASKS.md.

A reserve membership is a positive integer bitmask. Exterior rows are
(reserve union, mark bit) pairs. A Plan describes a finite target without
expanding its very large family of exterior vertices. All probability
claims are separate from this audit.
"""
from collections import Counter
from dataclasses import dataclass
from functools import reduce
from itertools import combinations, product
from math import comb
from operator import or_

from reserve_split import feasible as split_feasible


def unions(masks):
    result = {0}
    for mask in masks:
        result |= {i | mask for i in result}
    return result


def contained(a, b):
    return a & b == a


def safe_masks(masks, rows):
    joins = unions(masks)
    if not masks or any(m <= 0 for m in masks):
        raise ValueError("Supply a nonempty family of nonzero memberships.")
    if any(i not in joins or bit not in (0, 1) for i, bit in rows):
        raise ValueError("An exterior row is not a union of memberships with a mark bit.")
    incomplete = {i for i in joins if (i, 0) not in rows or (i, 1) not in rows}
    return {m for m in masks if not any(contained(m, i) for i in incomplete)}


@dataclass(frozen=True)
class Plan:
    critical: bool
    large: tuple
    small: tuple
    exceptions: tuple
    copies: int
    ordinary_copies: int
    pieces: int

    def small_count(self):
        return len(self.small)*(self.copies if self.critical else self.pieces)

    def order(self):
        size = self.pieces
        r = len(self.exceptions)
        s = self.small_count()
        lists = ((1 << (2*size-1))-1 if self.critical else
                 sum(comb(2*size, i) for i in range(size)))
        return 2*size+1+r+s+self.ordinary_copies*lists*(1 << (1+r+s))

    def projected_rows(self):
        # All ordinary rows see some large piece and arbitrary small masks.
        # Omitting just unwanted large pieces takes strictly fewer than L misses.
        big = unions(self.large) - {0}
        return set(self.exceptions) | {(g | h, u) for g in big
                                       for h in unions(self.small) for u in (0, 1)}

    def expand(self, limit=10000):
        """Return membership and successor bitmasks, including all bulk edges."""
        size = self.pieces
        if size > limit or 2*size >= limit.bit_length()+1 or self.order() > limit:
            raise ValueError("Target exceeds expansion limit. Use projected_rows instead.")
        r = len(self.exceptions)
        s = self.small_count()
        x = 2*size
        w = x+1
        small_start = w+r
        bulk = small_start+s
        all_a = (1 << size)-1
        all_c = all_a << size
        all_w = ((1 << r)-1) << w
        all_small = ((1 << s)-1) << small_start
        labels = [1]*size+[4*self.large[i % len(self.large)] for i in range(size)]
        labels += [2]+[0]*r
        each = self.copies if self.critical else size
        labels += [4*m for m in self.small for _ in range(each)]
        positions = r+s if self.critical else r
        always = all_c | (0 if self.critical else all_small)
        by_word = [always | ((i % (1 << positions)) << w) for i in range(size)]
        edges = by_word*2 + [all_c | all_w | all_small]
        for i, u in self.exceptions:
            hits = sum(1 << v for v in range(small_start, bulk)
                       if contained(labels[v] >> 2, i))
            edges.append(all_a | all_w | hits | (u << x))
        if self.critical:
            edges.extend([all_c | all_w | all_small]*s)
        else:
            edges.extend(by_word*len(self.small))
        for count in range(size+int(self.critical)):
            for omitted in combinations(range(2*size), count):
                missing = sum(1 << v for v in omitted)
                if count == size and (size in omitted or missing == all_a):
                    continue
                for bits in range(1 << (1+r+s)):
                    edges.extend([((all_a | all_c) ^ missing) | (bits << x)]*self.ordinary_copies)
        labels.extend([0]*(len(edges)-bulk))
        centre = (1 << len(labels))-(1 << bulk)
        return labels, [e | centre for e in edges]


def plan(masks, rows, copies=1, mark_demand=1, *, ordinary_copies=None):
    """Return None for an excluded support, otherwise a fixed target plan.

    copies is a common lower bound for all non-mark rows. For unequal
    demands use their maximum. Optionally override the number of copies of
    each ordinary signature. Invalid unions are rejected as malformed.
    """
    if ordinary_copies is None:
        ordinary_copies = copies
    if copies < 1 or mark_demand < 1 or ordinary_copies < 1:
        raise ValueError("Demands must be positive.")
    masks, rows = set(masks), set(rows)
    safe = safe_masks(masks, rows)
    critical = (0, 0) in rows or (0, 1) in rows
    if mark_demand > 1 or not safe:
        return None
    if critical and reduce(or_, safe) != reduce(or_, masks):
        return None
    large = tuple(sorted(safe)) if critical else (min(safe),)
    small = tuple(sorted(masks.difference(large)))
    exceptions = [row for row in sorted(rows) if not any(contained(m, row[0])
                                                          for m in large)]*copies
    if critical:
        while 1 << (len(exceptions)+copies*len(small)) < copies*len(large):
            exceptions.append(exceptions[0])
        size = 1 << (len(exceptions)+copies*len(small))
    else:
        words = 1 << len(exceptions)
        size = ((copies+words-1)//words)*words
    return Plan(critical, large, small, tuple(exceptions), copies, ordinary_copies, size)


def check_plan(masks, rows, p):
    assert p.projected_rows() == rows
    assert p.pieces >= len(p.large)*p.copies
    assert set(p.large).isdisjoint(p.small)
    assert set(p.large).union(p.small) == set(masks)
    for (i, _), count in Counter(p.exceptions).items():
        small_union = reduce(or_, (m for m in p.small if contained(m, i)), 0)
        assert small_union == i and count >= p.copies
        assert p.critical or i != 0
    if p.pieces > 6 or p.order() > 10000:
        return False
    labels, edges = p.expand()
    assert len(labels) == len(edges) == p.order()
    full = (1 << len(labels))-1
    assert any(e == full for e in edges)
    active = [(1 << j, a) for j, a in enumerate(labels) if a]
    hits = Counter((own, reduce(or_, (a for bit, a in active if e & bit), 0))
                   for own, e in zip(labels, edges, strict=True))
    reserve = reduce(or_, masks) << 2
    required = {(x, reserve) for x in (1, 2, *(4*m for m in masks))}
    required.update((0, 1 | (u << 1) | (i << 2)) for i, u in rows)
    assert hits.keys() == required
    assert all(n == 1 if own == 2 else n >= p.copies for (own, _), n in hits.items())
    return True


def disjoint_audit(d):
    masks = [1 << i for i in range(d)]
    pivot = [sum(3 << (2*i) for i in range(1 << d) if i & m) for m in masks]
    universe = (1 << (2 << d))-1
    passed = expanded = 0
    for code in range(universe+1):
        rows = {(i, u) for i in range(1 << d) for u in (0, 1) if code >> (2*i+u) & 1}
        p = plan(masks, rows)
        expected = ((code | 3) == universe if code & 3 else
                    any(code & need == need for need in pivot))
        if d == 2:
            assert expected == split_feasible(code)
        assert (p is not None) == expected
        if p is not None:
            assert plan(masks, rows, mark_demand=2) is None
            passed += 1
            expanded += check_plan(masks, rows, p)
            expanded += check_plan(masks, rows, plan(masks, rows, 2))
    count = 3+sum((-1)**(i+1)*comb(d, i)*4**((1 << (d-i))-1) for i in range(1, d+1))
    assert passed == count
    print(f"{d} disjoint reserves: {passed}/{universe+1} accepted, {expanded} expanded targets.")


def overlap_audit():
    # All families with union 3, including nested and redundant memberships.
    counts = {}
    for code in range(1, 8):
        masks = [m for m in (1, 2, 3) if code >> (m-1) & 1]
        if reduce(or_, masks) != 3:
            continue
        pairs = list(product(sorted(unions(masks)), (0, 1)))
        passed = 0
        for n in range(1 << len(pairs)):
            rows = {row for j, row in enumerate(pairs) if n >> j & 1}
            p = plan(masks, rows)
            if p:
                passed += 1
                check_plan(masks, rows, p)
        counts[tuple(masks)] = passed
    assert counts == {(3,): 4, (1, 2): 10, (1, 3): 16, (2, 3): 16, (1, 2, 3): 64}
    # A full cover can require two overlapping safe masks, while a third
    # mask is only a bounded supplier. No mask is the full reserve.
    masks = {3, 5, 1}
    rows = {(i, u) for i in (3, 5, 7) for u in (0, 1)} | {(0, 1), (1, 0)}
    p = plan(masks, rows)
    assert p.critical and p.large == (3, 5) and p.small == (1,)
    check_plan(masks, rows, p)
    print("Two-bit membership families:", counts)


def three_index_census():
    # Different present memberships can have the same closure under unions.
    # Count only attainable exterior hits and keep indices labelled.
    total = accepted = families = direct = 0
    for code in range(1, 128):
        masks = {m for m in range(1, 8) if code >> (m-1) & 1}
        if reduce(or_, masks) != 7:
            continue
        families += 1
        nonempty = sorted(unions(masks)-{0})
        total += 4**(len(nonempty)+1)
        # Direct enumeration of both-bit requirements. Each nonempty
        # pattern assignment has four possible empty-union bit sets.
        required = {m: sum(3 << (2*j) for j, i in enumerate(nonempty) if contained(m, i))
                    for m in masks}
        for code_bits in range(4**len(nonempty)):
            cover = reduce(or_, (m for m, need in required.items() if code_bits & need == need), 0)
            direct += 4 if cover == 7 else int(cover != 0)
        # The three options missing a bit have the same effect on safety.
        for bits in range(1 << len(nonempty)):
            rows = {(i, u) for j, i in enumerate(nonempty) if bits >> j & 1 for u in (0, 1)}
            weight = 3**(len(nonempty)-bits.bit_count())
            for empty, factor in ((set(), 1), ({(0, 0)}, 3)):
                p = plan(masks, rows | empty)
                if p:
                    assert p.projected_rows() == rows | empty
                    accepted += weight*factor
    assert direct == accepted
    assert (families, total, accepted) == (109, 1399696, 199399)
    print(f"Three reserve indices: {families} membership families, {accepted}/{total} accepted.")


def stopping_audit():
    # For a block of three rows, condition on a first success at position 1.
    # Its reserve word is uniform at fixed weight, the preceding row excludes
    # the qualifying patterns and the last row is unrestricted.
    for t in (2, 3):
        words = list(range(1 << (t+1)))
        for j in range(1, t+1):
            for bit in (0, 1):
                good = {v for v in words if v & 1 == bit and (v >> 1).bit_count() == j}
                assert len(good) == comb(t, j)
                accepted = [(u, v, w) for u, v, w in product(words, repeat=3)
                            if u not in good and v in good]
                assert len(accepted) == (len(words)-len(good))*len(good)*len(words)
                for index, eligible in enumerate((set(words)-good, good, set(words))):
                    assert Counter(row[index] for row in accepted) == Counter(
                        {v: len(accepted)//len(eligible) for v in eligible})
                assert sum(((u & v) >> 1).bit_count() for u, v in product(good, repeat=2))*t == (
                    j*j*len(good)**2)
    print("First-success conditioning and collision counts passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    for d in (1, 2, 3):
        disjoint_audit(d)
    overlap_audit()
    three_index_census()
    stopping_audit()
