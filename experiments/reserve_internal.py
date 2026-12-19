"""Finite construction for RESERVE_INTERNAL.md. No asymptotic checks.

The core argument is a set of reserve hits. The mark has one hit mask.
Reserve rows are (membership, hit) pairs. Exterior rows are (hit, mark bit)
pairs. An omitted full-hit representative is outside the input family.
"""
from collections import Counter
from dataclasses import dataclass
from functools import reduce
from itertools import combinations, product
from math import comb
from operator import and_, or_

from reserve_masks import contained, safe_masks, unions, plan as old_plan


def subsets(items):
    items = sorted(items)
    return (set(group) for n in range(len(items)+1) for group in combinations(items, n))


def join(items):
    return reduce(or_, items, 0)


@dataclass(frozen=True)
class Plan:
    large: tuple
    small: tuple  # split into pieces in the upper construction only
    common: dict  # required hit -> common safe membership
    mark: int
    core_extra: tuple
    reserve_extra: tuple
    exterior_extra: tuple
    copies: int
    pieces: int
    restricted: tuple  # special source indices used as incoming bits

    @property
    def critical(self):
        return any(i == 0 for i, _ in self.exterior_extra)

    @property
    def special(self):
        return (self.mark, *self.core_extra, *(i for _, i in self.reserve_extra))

    @property
    def words(self):
        return 1 << (len(self.exterior_extra)+len(self.reserve_extra))

    @property
    def light(self):
        return 2*self.words*((1 << len(self.core_extra))-1)

    def piece(self, index):
        """Return (membership, regular hit, word to W and D, incoming bits)."""
        word = index % self.words
        if not self.critical:
            return self.large[0], next(iter(self.common)), word, 0
        p = index // self.words
        w_count = 1 << len(self.exterior_extra)
        d_word = word // w_count
        hit = join(self.large) | join(m for j, (m, _) in enumerate(self.reserve_extra)
                                      if d_word >> j & 1)
        mask = self.common[hit]
        if d_word+1 == 1 << len(self.reserve_extra) and p.bit_count() <= 1:
            candidate = self.large[word % w_count % len(self.large)]
            if not p or contained(candidate, self.special[self.restricted[p.bit_length()-1]]):
                mask = candidate
        return mask, hit, word, p

    def projected_exterior(self):
        rest = (*self.small, *(m for m, _ in self.reserve_extra))
        return set(self.exterior_extra) | {
            (i | j, u) for i in unions(self.large)-{0} for j in unions(rest) for u in (0, 1)}

    def order(self):
        """Compute the exact order for moderately sized parameter values."""
        l = self.pieces
        weight = l//self.words
        count = sum(comb(self.light, s)*sum(comb(2*l, i) for i in range(l-weight*s))
                    for s in range(min(self.light, (l-1)//weight)+1))
        if self.critical:
            count += comb(2*l-1, l)-1  # mixed, leaving the distinguished C piece
        free = len(self.special)+len(self.exterior_extra)+l*len(self.small)
        return 2*l+free+self.light+self.copies*count*(1 << free)

    def expand(self, limit=10000):
        """Return membership and successor bitmasks, bit 0 core, bit 1 mark."""
        l = self.pieces
        if l > limit.bit_length() or self.light > limit or self.order() > limit:
            raise ValueError("Target exceeds expansion limit.")
        a, m, r = len(self.core_extra), len(self.reserve_extra), len(self.exterior_extra)
        x = 2*l
        w = x+1+a
        d = w+r
        small = d+m
        light = small+l*len(self.small)
        bulk = light+self.light
        core = (1 << l)-1
        big = core << l
        all_w = ((1 << r)-1) << w
        all_small = (1 << light)-(1 << small)
        every_light = (1 << bulk)-(1 << light)
        pieces = [self.piece(i) for i in range(l)]
        labels = [1]*l+[4*mask for mask, *_ in pieces]
        labels += [2]+[1]*a+[0]*r+[4*mask for mask, _ in self.reserve_extra]
        labels += [4*mask for mask in self.small for _ in range(l)]
        by_word = [big | all_small | (word << w) for _, _, word, _ in pieces]
        edges = by_word*2

        def matching(start, end, hit):
            return sum(1 << v for v in range(start, end) if contained(labels[v] >> 2, hit))

        def special_edges(j):
            hit = self.special[j]
            c = big
            if j in self.restricted:
                bit = self.restricted.index(j)
                c = sum(1 << (l+i) for i, (_, _, _, p) in enumerate(pieces) if p >> bit & 1)
            return c | all_w | matching(d, light, hit)

        edges.extend(special_edges(j) for j in range(1+a))
        for hit, bit in self.exterior_extra:
            selected = matching(d, small, hit) if self.critical else matching(small, light, hit)
            edges.append(core | (((1 << a)-1) << (x+1)) | (bit << x) | all_w | selected)
        edges.extend(special_edges(1+a+i) for i in range(m))
        edges.extend(by_word*len(self.small))
        for u, bit, word in product(range(1, 1 << a), (0, 1), range(self.words)):
            edges.append(big | all_small | (u << (x+1)) | (bit << x) | (word << w))
        assert len(edges) == bulk
        edges = [e | every_light for e in edges]
        weight = l//self.words
        for s in range(min(self.light, (l-1)//weight)+1):
            for missed_light in combinations(range(light, bulk), s):
                keep = every_light - sum(1 << i for i in missed_light)
                for n in range(l-s*weight+int(self.critical and not s)):
                    for missed in combinations(range(2*l), n):
                        omitted = sum(1 << i for i in missed)
                        if n == l and (l in missed or omitted == core):
                            continue
                        fixed = keep | ((core | big) ^ omitted)
                        for free in range(1 << (light-x)):
                            edges.extend([fixed | (free << x)]*self.copies)
        labels.extend([0]*(len(edges)-len(labels)))
        everyone = (1 << len(labels))-(1 << bulk)
        return labels, [e | everyone for e in edges]


def plan(core, mark, reserve, exterior, copies=1, mark_demand=1):
    """Return None on exclusion. Use the largest non-mark demand as copies."""
    core, reserve, exterior = set(core), set(reserve), set(exterior)
    masks = {m for m, _ in reserve}
    safe = safe_masks(masks, exterior)
    full = join(masks)
    joins = unions(masks)
    hits = core | {mark} | {i for _, i in reserve}
    if not core or not hits <= joins or not all((m, full) in reserve for m in masks):
        raise ValueError("Need core rows, attainable hits and a full row for each membership.")
    if min(copies, mark_demand) < 1:
        raise ValueError("Demands must be positive.")
    critical = any(i == 0 for i, _ in exterior)
    common = {m for m in safe if contained(m, reduce(and_, hits))}
    required = {i for i in joins if contained(join(safe), i)} if critical else {full}
    if mark_demand > 1 or not common or not required <= core:
        return None
    choices = {}
    for i in sorted(required):
        ready = [m for m in common if (m, i) in reserve]
        if not ready:
            return None
        choices[i] = min(ready)
    large = tuple(sorted(safe)) if critical else (choices[full],)
    small = () if critical else tuple(sorted(masks-set(large)))
    extra_a = tuple(sorted(core-required))*copies
    regular = {(m, full) for m in large+small} | {(m, i) for i, m in choices.items()}
    extra_d = tuple(sorted(reserve-regular))*copies
    extra_w = [row for row in sorted(exterior)
               if not any(contained(m, row[0]) for m in large)]*copies
    restricted = ()
    if critical:
        while 1 << len(extra_w) < copies*len(large):
            extra_w.append(extra_w[0])
        special = (mark, *extra_a, *(i for _, i in extra_d))
        restricted = tuple(j for j, hit in enumerate(special) if not contained(join(large), hit))
    words = 1 << (len(extra_d)+len(extra_w))
    size = (words << len(restricted)) if critical else ((copies+words-1)//words)*words
    return Plan(large, small, choices, mark, extra_a, extra_d, tuple(extra_w),
                copies, size, restricted)


def check_plan(p, core, mark, reserve, exterior, limit=1200):
    """Check internal rows from the pieces and, when small, the entire graph."""
    assert p.projected_exterior() == exterior
    assert p.pieces <= 8192
    pieces = [p.piece(i) for i in range(p.pieces)]
    assert set(m for m, *_ in pieces) == set(p.large)
    a_rows = Counter(p.core_extra)
    d_rows = Counter(p.reserve_extra)
    for m, i, word, _ in pieces:
        visible = word >> len(p.exterior_extra)
        got = join(p.large+p.small) | join(x for j, (x, _) in enumerate(p.reserve_extra)
                                          if visible >> j & 1)
        assert got == i
        a_rows[i] += 1
        d_rows[m, i] += 1
        for mask in p.small:
            d_rows[mask, i] += 1
    assert a_rows.keys() == core and d_rows.keys() == reserve
    assert min(*a_rows.values(), *d_rows.values()) >= p.copies
    for j, hit in enumerate(p.special):
        seen = list(p.large)
        if j in p.restricted:
            bit = p.restricted.index(j)
            seen = [m for m, _, _, v in pieces if v >> bit & 1]
        seen.extend(m for m in p.small if contained(m, hit))
        seen.extend(m for m, _ in p.reserve_extra if contained(m, hit))
        assert join(seen) == hit
    for (i, _), n in Counter(p.exterior_extra).items():
        eligible = [m for m, _ in p.reserve_extra] if p.critical else p.small
        assert join(m for m in eligible if contained(m, i)) == i and n >= p.copies
    if p.light:
        assert all((i, u) in exterior for i in p.common for u in (0, 1))
    if p.pieces > limit.bit_length() or p.order() > limit:
        return 0
    labels, edges = p.expand(limit)
    assert len(labels) == len(edges) == p.order()
    universe = (1 << len(labels))-1
    assert all(e <= universe for e in edges) and universe in edges
    active = [(1 << j, own) for j, own in enumerate(labels) if own]
    actual = Counter((own, join(mask for bit, mask in active if bit & e))
                     for own, e in zip(labels, edges, strict=True))
    expected = {(1, 4*i) for i in core} | {(2, 4*mark)}
    expected.update((4*m, 4*i) for m, i in reserve)
    expected.update((0, 1+2*u+4*i) for i, u in exterior)
    assert actual.keys() == expected
    assert all(n == 1 if own == 2 else n >= p.copies for (own, _), n in actual.items())
    return len(edges)


def census(masks):
    full, joins = join(masks), unions(masks)
    full_rows = {(m, full) for m in masks}
    candidates = list(product(joins, (0, 1)))
    # A missing full core row or a zero intersection cannot pass, for any exterior.
    # Partition by internal rows first, and count this excluded complement in total.
    total = (2**len(joins)-1)*len(joins)*2**(len(masks)*(len(joins)-1)+len(candidates))
    viable = []
    for core in subsets(joins):
        if full not in core or 0 in core:
            continue
        for mark in joins-{0}:
            for more in subsets(product(masks, joins-{full, 0})):
                reserve = full_rows | more
                common = {m for m in masks if all(contained(m, h) for h in core | {mark})
                          and all(contained(m, h) for _, h in reserve)}
                if common:
                    viable.append((core, mark, reserve, common))
    passed = expanded = old = 0
    for exterior in subsets(candidates):
        safe = {m for m in masks if all((m | h, u) in exterior for h, u in candidates)}
        critical = any((0, u) in exterior for u in (0, 1))
        forced = {join(safe) | h for h in unions(masks-safe)} if critical else {full}
        for core, mark, reserve, common in viable:
            expected = all(i in core and any((m, i) in reserve for m in safe & common)
                           for i in forced)
            p = plan(core, mark, reserve, exterior)
            assert expected == (p is not None)
            if core == {full} and mark == full and reserve == full_rows:
                assert expected == (old_plan(masks, exterior) is not None)
                old += expected
            if p:
                passed += 1
                expanded += bool(check_plan(p, core, mark, reserve, exterior))
    print(f"{sorted(masks)}: {passed}/{total} accepted, {old} all-full, {expanded} expanded.")
    return passed, total, old


def examples():
    exterior = set(product((1, 3), (0, 1)))
    reserve = {(1, 1), (1, 3), (2, 3)}
    args = ({1, 3}, 1, reserve, exterior)
    p = plan(*args)
    assert p.light == 4 and check_plan(p, *args) == 301
    critical = exterior | {(0, 1)}
    args = ({1, 3}, 1, reserve, critical)
    p = plan(*args)
    assert p.common == {1: 1, 3: 1} and check_plan(p, *args) == 1027
    assert plan({3}, 1, reserve, critical) is None
    assert plan({1, 3}, 1, reserve-{(1, 1)}, critical) is None
    assert plan({1, 3}, 1, reserve, critical, mark_demand=2) is None
    assert plan({0, 3}, 1, reserve, exterior) is None
    assert plan({3}, 0, reserve, exterior) is None
    assert plan({3}, 2, reserve, exterior) is None
    # All masks safe, restricted incoming mark, one exceptional exterior.
    args = ({3}, 1, {(1, 3), (2, 3)}, critical | {(2, 0), (2, 1)})
    p = plan(*args)
    assert p.restricted == (0,) and check_plan(p, *args) == 518
    # Force a different common membership for each of two proper hits.
    masks = {1, 2, 4, 8}
    rows = {(i, u) for i in range(16) if i & 3 for u in (0, 1)} | {(0, 0)}
    reserve = {(m, 15) for m in masks} | {(1, 3), (2, 7), (1, 11)}
    args = ({3, 7, 11, 15}, 3, reserve, rows)
    p = plan(*args, copies=2)
    assert p.common[7] == 2 and p.common[11] == 1
    check_plan(p, *args)
    # Simultaneous restricted sources, light classes and mixed lists.
    args = ({1, 3}, 1, {(1, 3), (2, 1), (2, 3)}, critical | {(2, 0), (2, 1)})
    p = plan(*args, copies=2)
    assert p.light and len(p.restricted) == 5
    check_plan(p, *args)
    # Sparse exterior selection in a pool avoided by the special sources.
    args = ({1, 3}, 1, {(1, 3), (2, 3)}, exterior | {(2, 0)})
    p = plan(*args)
    assert check_plan(p, *args) == 301
    print("Partial-hit examples passed, including targets of orders 301, 518 and 1027.")


def disjoint_scan():
    """Independent bit-level count without filtering candidate tables."""
    counts = Counter()
    tested = 0
    # Bits of a, c and d give hits of the core and of memberships 1 and 2.
    # The latter two always contain the full-hit bit. The mark has hit b.
    for a, b, c, d in product(range(1, 16), range(4), range(8, 16), range(8, 16)):
        common = reduce(and_, (i for i in range(4) if (a | c | d) >> i & 1), b)
        for e in range(256):
            tested += 1
            safe = sum(i for i in (1, 2) if e & 192 == 192 and e >> (2*i) & 3 == 3)
            if not safe & common:
                continue
            needed = [i for i in range(4) if i & safe == safe] if e & 3 else [3]
            if all(a >> i & 1 and ((safe & common & 1 and c >> i & 1) or
                                   (safe & common & 2 and d >> i & 1)) for i in needed):
                counts[bool(e & 3), safe == 3] += 1
    assert tested == 983040 and sum(counts.values()) == 292
    assert counts[True, False] == 72
    print(f"Direct scan of {tested} tables: 72 critical passes lack a safe cover.")


def kernel_audit():
    # Enumerate all internal rows restricted to the t reserve columns.
    # An independent D misses itself in every row belonging to D.
    for n in range(2, 6):
        for t in range(1, min(3, n-1)+1):
            all_d = [[sum(1 << j for j in group) for group in combinations(range(t), l)]
                     for l in range(1, t+1)]
            counts = Counter()
            for cols in product(range(1 << t), repeat=n):
                for l, choices in enumerate(all_d, 1):
                    for d in choices:
                        if any(cols[i] & d for i in range(t) if d >> i & 1):
                            continue
                        misses = sum(not (word & d) for word in cols)-l
                        counts[l, misses] += 1
            for l in range(1, t+1):
                base = comb(t, l) << (n*(t-l))
                for r in range(n-l+1):
                    assert counts[l, r] == base*comb(n-l, r)*((1 << l)-1)**(n-l-r)
                assert sum(counts[l, r]*8**(n-l-r) for r in range(n-l+1)) == (
                    base*(8*(1 << l)-7)**(n-l))
    # 0.9 log_2(5/3) > 0.65, clearing denominators.
    assert 5**18 > 2**13 * 3**18
    print("Reserve kernel counts and the weighted miss estimate passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    examples()
    kernel_audit()
    disjoint_scan()
    expected = {(3,): (4, 192, 4), (1, 2): (292, 983040, 10),
                (1, 3): (76, 21504, 16), (2, 3): (76, 21504, 16),
                (1, 2, 3): (1056, 7864320, 64)}
    for family in subsets({1, 2, 3}):
        if join(family) == 3:
            assert census(family) == expected[tuple(sorted(family))]
