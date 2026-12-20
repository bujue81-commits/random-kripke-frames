"""Finite audits for DISJOINT_RESERVES.md. All limiting statements are separate.

A support is a set of (membership, hit) pairs on bits A=1, B=2 and
reserve bits 4 and 8. Each internal membership occurs. A mark has one row
and one point. The two reserve names are interchangeable.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb

from refinement import refinement_counts
from reserve_internal import Plan, check_plan, join, plan, subsets


def support(a, b, c, d, exterior):
    internal = {(m, 4*i) for m, hits in ((1, a), (2, [b]), (4, c), (8, d)) for i in hits}
    return frozenset(internal | {(0, 1+2*u+4*i) for i, u in exterior})


def decode(table):
    hits = [{h >> 2 for m, h in table if m == own} for own in (1, 2, 4, 8)]
    exterior = {(h >> 2, (h >> 1) & 1) for m, h in table if m == 0}
    a, marks, c, d = hits
    if not (a and len(marks) == 1 and c and d):
        raise ValueError("All four memberships and exactly one mark row are required.")
    b = next(iter(marks))
    if any(not 0 <= h < 16 for _, h in table) or table != support(a, b, c, d, exterior):
        raise ValueError("Invalid membership or hit mask.")
    return a, b, c, d, exterior


def branch(a, b, c, d, exterior):
    """Classify a well-formed table. Return the common reserve bit if needed."""
    if 3 in c and 3 in d:
        reserve = {(m, i) for m, hits in ((1, c), (2, d)) for i in hits}
        if plan(a, b, reserve, exterior):
            return "full", 0
        return None
    for i, j, big, independent in ((1, 2, c, d), (2, 1, d, c)):
        if independent != {i} or not (3 in a and 3 in big):
            continue
        if not (a | big | {b}) <= {i, 3}:
            continue
        if not set(product((i, 3), (0, 1))) <= exterior:
            continue
        if i in a and i in big:
            return "bounded", i
        if b != 3 or i not in a | big:
            continue
        empty, other = (sum(1 << u for h, u in exterior if h == v) for v in (0, j))
        mode = {(0, 0): "upper", (0, 3): "middle", (3, 3): "lower"}.get((empty, other))
        if mode:
            return mode, i
    return None


@lru_cache(maxsize=1)
def passing():
    """Generate the catalogue after necessary full core and common-hit filters."""
    rows = {}
    for i in (1, 2):
        for a, b, c, d in product(({3}, {i, 3}), (i, 3),
                                  ({3}, {i}, {i, 3}), ({3}, {i}, {i, 3})):
            for rest in subsets(product((0, 3-i), (0, 1))):
                exterior = rest | set(product((i, 3), (0, 1)))
                mode = branch(a, b, c, d, exterior)
                if mode:
                    rows[support(a, b, c, d, exterior)] = mode
    return rows


def direct_scan():
    """Check all 15^3 * 4 * 256 choices independently using bitsets of hits."""
    total = 0
    accepted = set()
    masks = {bits: {i for i in range(4) if bits >> i & 1} for bits in range(1, 16)}
    for a, b, c, d in product(masks, range(4), masks, masks):
        common = b
        for h in masks[a] | masks[c] | masks[d]:
            common &= h
        for e in range(256):
            total += 1
            if not a & 8 or not common or e & 192 != 192:
                continue
            safe = (1 if e & 12 == 12 else 0) + (2 if e & 48 == 48 else 0)
            oriented = safe & common
            if not oriented:
                continue
            if c & d & 8:
                # With an empty exterior hit, a unique safe colour must
                # have its own partial row and a matching partial core row.
                if e & 3 and safe != 3 and not (a & (c if safe == 1 else d) & (1 << safe)):
                    continue
            else:
                if oriented == 3:
                    continue
                leader, second = (c, d) if oriented == 1 else (d, c)
                if not leader & 8 or second != 1 << oriented:
                    continue
                partial = (a | leader) & (1 << oriented)
                if not partial:
                    continue
                if not a & leader & partial:
                    other = e >> (2*(3-oriented)) & 3
                    if b != 3 or (e & 3, other) not in ((0, 0), (0, 3), (3, 3)):
                        continue
            exterior = {(i, u) for i, u in product(range(4), range(2)) if e >> (2*i+u) & 1}
            accepted.add(support(masks[a], b, masks[c], masks[d], exterior))
    assert total == 3456000
    assert accepted == passing().keys()
    counts = Counter(name for name, _ in passing().values())
    assert counts == {"full": 292, "bounded": 64, "upper": 4, "middle": 4, "lower": 4}
    print(f"Direct scan: {len(accepted)}/{total} accepted. Branches: {dict(counts)}")


class BoundedPlan(Plan):
    """Use the critical partition even without an empty exterior hit."""

    @property
    def critical(self):
        return True

    def piece(self, index):
        word = index % self.words
        c = self.large[0]
        return c, 3 if word >> len(self.exterior_extra) else c, word, 0


def bounded_plan(i, mark, exterior, copies):
    w = tuple(sorted((h, u) for h, u in exterior if not h & i))*copies
    d = ((3-i, i),)*copies
    return BoundedPlan((i,), (), {i: i, 3: i}, mark, (), d, w,
                       copies, copies << (len(w)+len(d)), ())


def unit_target(i, partial_core, mode, *, wide_middle=False):
    """Concrete unit-demand targets from the three windows.

    Internal vertices are U, regular core, mark, regular C and D.
    U consists of the sources missing D in either the core or C.
    """
    if mode not in ("upper", "middle", "lower"):
        raise ValueError("Expected a growing independent set.")
    labels = [1 if partial_core else 4*i, 1, 2, 4*i, 4*(3-i)]
    all_c = 8 if partial_core else 9
    edges = [all_c | (16 if j in (1, 2, 3) else 0) for j in range(5)]
    light, regular = [], []
    for v in range(32):
        u, a, x, c, d = (bool(v >> j & 1) for j in range(5))
        if not a and not (partial_core and u):
            continue
        if not c:
            if not a or mode == "upper":
                continue
            if mode == "middle":
                if not (u and d if partial_core else u or d):
                    continue
                # In the narrower middle window with U in C, rows
                # hitting U alone become large enough for universal access.
                if partial_core or not u or (wide_middle and not d):
                    light.append(v)
                    continue
        regular.append(v)
    # In the 17-point case this is the indexing of KernelSeventeen.lean.
    regular.sort(key=lambda v: (v & 3, v & 4, v & 16, v & 8))
    edges.extend(light)
    all_light = (1 << len(light))-1
    edges = [e | (all_light << 5) for e in edges]
    bulk = len(edges)
    for v in regular:
        if v & 2 and v & 8:
            edges.extend(v | (hits << 5) for hits in range(all_light+1))
        else:
            edges.append(v | (all_light << 5))
    labels.extend([0]*(len(edges)-len(labels)))
    everyone = (1 << len(edges))-(1 << bulk)
    return labels, [e | everyone for e in edges]


def graph_support(labels, edges):
    active = [(1 << j, m) for j, m in enumerate(labels) if m]
    return Counter((m, join(v for bit, v in active if e & bit))
                   for m, e in zip(labels, edges, strict=True))


def target_audit():
    sizes = {}
    bounded = 0
    for table, (mode, i) in passing().items():
        if mode == "full":
            continue
        a, b, c, d, ext = decode(table)
        if mode == "bounded":
            reserve = {(m, h) for m, hits in ((1, c), (2, d)) for h in hits}
            for copies in (1, 2):
                scheme = bounded_plan(i, b, ext, copies)
                bounded += bool(check_plan(scheme, a, b, reserve, ext))
            continue
        labels, edges = unit_target(i, i in a, mode)
        assert graph_support(labels, edges).keys() == table
        assert len(labels) == len(edges)
        assert max(edges) == (1 << len(labels))-1
        assert refinement_counts(labels, edges) == (5, len(table), len(edges))
        sizes[mode, i in a] = len(labels)
        if mode == "middle" and i not in a:
            large, wide = unit_target(i, False, mode, wide_middle=True)
            assert len(wide) == 139 and graph_support(large, wide).keys() == table
            assert refinement_counts(large, wide) == (5, 11, 43, 139)
    assert sizes == {("upper", True): 17, ("upper", False): 13,
                     ("middle", True): 43, ("middle", False): 43,
                     ("lower", True): 25, ("lower", False): 21}
    labels, edges = unit_target(1, True, "upper")
    assert labels[:5] == [1, 1, 2, 4, 8]
    assert len({(labels[j], e & 31) for j, e in enumerate(edges)}) == 17
    for j, e in enumerate(edges[5:]):
        assert e & 31 == (1+j//4) + 4*(j//2 % 2) + 8 + 16*(j % 2)
    print(f"Checked 12 growing cases, 128 bounded plans ({bounded} expanded), orders {sizes}.")


def word_audit():
    """Count the joint event directly on all words on up to four columns."""
    checked = 0
    for l in range(1, 4):
        for j in range(l+1):
            d = l-j
            union = l+d
            if union > 4:
                continue
            left, right = (1 << l)-1, ((1 << l)-1) << d
            q, h = 1 << l, 1 << d
            for core, z in product((False, True), range(3)):
                single = joint = 1
                for row in range(union+z):
                    def good(mask, word):
                        if mask >> row & 1:
                            return not word & mask
                        return (core and row < union) or bool(word & mask)
                    words = range(1 << union)
                    single *= sum(good(left, w) for w in words)
                    joint *= sum(good(left, w) and good(right, w) for w in words)
                assert single == h**(union+z)*(q if core else q-1)**d*(q-1)**z
                assert joint == (h if core else h-1)**(2*d)*(q*h+1-2*h)**z
                assert joint*((1 << j)*(q-1))**d <= single
                checked += 1
    print(f"Checked {checked} joint word counts for overlapping independent sets.")


def moment_audit():
    """Independent first and second moment sums over the full 5-by-3 array."""
    t, a = 3, 2
    n = t+a
    for l in range(1, t+1):
        candidates = [m for m in range(1, 1 << t) if m.bit_count() == l]
        q = 1 << l
        for core in (True, False):
            first = second = 0
            for rows in product(range(1 << t), repeat=n):
                count = 0
                for m in candidates:
                    if any(rows[r] & m for r in range(t) if m >> r & 1):
                        continue
                    required = range(t, n) if core else (r for r in range(t) if not m >> r & 1)
                    count += all(rows[r] & m for r in required)
                first += count
                second += count*count
            hits = a if core else t-l
            predicted = comb(t, l)*(q-1)**hits << (n*t-l*(l+hits))
            assert first == predicted
            pairs = 0
            for d in range(min(l, t-l)+1):
                h = 1 << d
                z = a if core else t-l-d
                multiplicity = comb(t, l)*comb(l, d)*comb(t-l, d)
                joint = (h if core else h-1)**(2*d)*(q*h+1-2*h)**z
                pairs += multiplicity*joint << (n*t-(l+d)*(l+d+z))
            assert second == pairs
    print("Both moments matched on all 32768 internal arrays for each size and condition.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    word_audit()
    moment_audit()
    target_audit()
    direct_scan()
