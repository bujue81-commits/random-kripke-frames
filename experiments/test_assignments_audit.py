"""Finite checks for the proof in paper/INDEPENDENT_TESTS.md.

Integers encode sets by their bits. No probability limit is inferred here.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb

from as_fmp_audit import profile


def union(xs):
    ans = 0
    for x in xs:
        ans |= x
    return ans


def subsets(xs):
    for i in range(len(xs)+1):
        for t in combinations(xs, i):
            yield frozenset(t)


def masks(rows):
    return {union(s) for s in subsets(sorted({m for m, _ in rows}))}


def compatible(rows, full):
    """Check the two clauses with no reference to the profile cells."""
    common = full
    for _, h in rows:
        common &= h
    possible = masks(rows)
    return {ell for ell in range(full+1)
            if all(any(not (m & ~(ell & common)) and h == (ell | o) for m, h in rows)
                   for o in possible)
            and union(m for m, h in rows if not m & ~ell and not ell & ~h) == ell}


def direct(rows, tags):
    """DP over actual cell assignments for two tests, enforcing all old rows."""
    ans = set()
    for ell in range(4):
        states = {0}
        for inc, out in tags:
            hit = ell | union(m for i, (m, _) in enumerate(rows) if out >> i & 1)
            choices = {m for m, h in rows if h == hit and
                       all(not (inc >> i & 1) or not m & ~old
                           for i, (_, old) in enumerate(rows))}
            states = {s | a for s in states for a in choices}
            if not states:
                break
        if ell in states:
            ans.add(ell)
    return ans


def profile_audit():
    count = 0
    for n in range(1, 4):
        tags, _ = profile([0]*n)
        for m in product(range(4), repeat=n):
            hits = masks([(a, 0) for a in m])
            for h in product(hits, repeat=n):
                rows = list(zip(m, h))
                assert compatible(rows, 3) == direct(rows, tags)
                if all(not (a and b) for a, b in rows):
                    complete = hits == {b for a, b in rows if not a}
                    assert compatible(rows, 3) == ({0} if complete else set())
                count += 1
    assert count == 2081
    print(f"Profile assignments: {count} labelled two-test tables, all masks checked.")


def construct(m, h, marked):
    """Build the fixed target for a unique nonempty omission.

    The first len(m) labels are active. Each exterior prototype is a distinct
    extra label, even if its hit mask occurs on several labels.
    """
    s = frozenset(range(len(m)))
    unmarked = s - marked
    assert unmarked and marked
    val = lambda a: union(m[i] for i in a)
    assert [a for a in subsets(s) if val(a) not in h] == [marked]
    labels = list(range(len(m)))
    edges = [set() for _ in m]
    blocks = [unmarked]
    # Give each mark-only pattern a whole block. Provide all compatible labels.
    for a in subsets(marked):
        if a == marked:
            continue
        start = len(labels)
        for i, hit in enumerate(h, len(m)):
            if hit == val(a):
                labels.append(i)
                edges.append(set(a))
        assert len(labels) > start
        blocks.append(frozenset(range(start, len(labels))))
    boundary = len(labels)
    for row in edges:
        row.update(range(len(m), boundary))
    # One point per matching label for every surviving exterior signature.
    chunks = frozenset().union(*blocks)
    for miss in subsets(chunks):
        if sum(Fraction(len(miss & b), len(b)) for b in blocks) >= 1:
            continue
        for a in subsets(marked):
            seen = a | (chunks - miss)
            assert seen & unmarked
            start = len(labels)
            for i, hit in enumerate(h, len(m)):
                if hit == val(seen & s):
                    labels.append(i)
                    edges.append(set(seen))
            assert len(labels) > start
    for row in edges:
        row.update(range(boundary, len(labels)))
    assert set(labels) == set(range(len(m)+len(h)))
    wanted = [0]*len(m) + list(h)
    assert all(val(row & s) == wanted[i] for row, i in zip(edges, labels, strict=True))
    assert all(set(range(boundary, len(labels))) <= row for row in edges)
    assert any(len(row) == len(edges) for row in edges[boundary:])
    return edges


def target_audit():
    count = largest = 0
    for d in range(2, 5):
        for k in range(2, 5):
            s = frozenset(range(k))
            for m in combinations(range(1, 1 << d), k):
                masks_by_set = {a: union(m[i] for i in a) for a in subsets(s)}
                freq = Counter(masks_by_set.values())
                for a, u in masks_by_set.items():
                    if not a or a == s or freq[u] != 1:
                        continue
                    assert len(a) <= d
                    for i in a:
                        assert m[i] & ~masks_by_set[a-{i}]
                    h = sorted(set(freq) - {u})
                    edges = construct(m, h, a)
                    largest = max(largest, len(edges))
                    count += 1
    # Repeated active masks and repeated exterior labels, including mark-only ones.
    construct([1, 2, 2], [0, 0, 2, 3, 3], {0})
    construct([1, 2, 4], [0, 1, 1, 2, 4, 5, 6, 7, 7], {0, 1})
    assert len(construct([1, 2], [0, 2, 3], {0})) == 5
    assert (count, largest) == (5597, 19)
    print(f"One omission: {count} targets (largest {largest} points), plus 3 regressions.")


def moments():
    # Exact single-row overlap identity, also for unequal marks on the same set.
    checks = 0
    for k in range(1, 5):
        for j in range(k+1):
            a = (1 << k)-1
            b = a << (k-j)
            for r in range(1, k+1):
                marks = [i for i in range(a+1) if i.bit_count() == r]
                for x, y in product(marks, repeat=2):
                    y <<= k-j
                    both = sum((row & a) == x and (row & b) == y for row in range(1 << (2*k-j)))
                    assert both == int(not ((x ^ y) & a & b))
                    assert Fraction(both, 1 << (2*k-j)) <= Fraction(1 << j, 4**k)
                    checks += 1
    # Enumerate directed frames with loops, count witnesses independently.
    for n in range(1, 5):
        counts = Counter()
        for rows in product(range(1 << n), repeat=n):
            for s in range(1, 1 << n):
                if any(row & s for i, row in enumerate(rows) if s >> i & 1):
                    continue
                used = {row & s for row in rows}
                k = s.bit_count()
                for r in range(1, k+1):
                    counts[k, r] += comb(k, r) - sum(x.bit_count() == r for x in used)
        for k in range(1, n+1):
            for r in range(1, k+1):
                assert counts[k, r] == (comb(n, k)*comb(k, r) * (2**k-1)**(n-k)
                                         * 2**(n*(n-k)))
    assert checks == 438
    print(f"Moments: {checks} row overlaps, all directed frames through order four.")


def marked_moments():
    # Check the two types of outside constraints directly, including the
    # orientation of x -> y in the barred case. Accumulate all eight squares.
    for n in range(2, 5):
        counts = Counter()
        for rows in product(range(1 << n), repeat=n):
            for k in range(2, n+1):
                s = (1 << k)-1
                unmarked = s-1
                if any(r & unmarked for r in rows[1:k]):
                    continue
                if (rows[0] & unmarked) not in (0, unmarked):
                    continue
                if len({r & 1 for r in rows[1:k]}) != 1:
                    continue
                bits = (rows[0] & 1) + 2*bool(rows[0] & unmarked) + 4*(rows[1] & 1)
                if not any((r & s) == 1 for r in rows[k:]):
                    counts[k, bits, 1] += 1
                if not any(rows[0] >> j & 1 and not rows[j] & s for j in range(k, n)):
                    counts[k, bits, 2] += 1
        for k, bits, c in product(range(2, n+1), range(8), (1, 2)):
            assert Fraction(counts[k, bits, c], 2**(n*n)) == (
                Fraction(1, 2**(k*k)) * (1-Fraction(1, c*2**k))**(n-k))
    print("Marked images: both edge directions and all eight squares through order four.")


def strict_certificate(rows):
    """Search tenths on one maximal hit mask per nonzero membership.

    Positive answers are exact. A negative result only means this search missed.
    """
    exterior = {h for m, h in rows if not m}
    forbidden = masks(rows) - exterior
    choices = []
    for m in (1, 2, 3):
        hits = {h for t, h in rows if t == m}
        maximal = [h for h in hits if not any(g != h and not (h & ~g) for g in hits)]
        choices.append([None] + [(m, h, w) for h in maximal
                                for w in (3, 5, 6, 8, 9, 11, 12, 15, 20)])
    for choice in product(*choices):
        groups = [a for a in choice if a is not None]
        if any(sum(w for m, _, w in groups if m & ~h) <= 10 for h in forbidden):
            continue
        if all(sum(w*v for _, h, w in part for m, _, v in part if m & ~h)
               < 10*sum(w for _, _, w in part) for part in subsets(groups) if part):
            return groups
    return None


def obstruction(rows):
    for t in (1, 2, 3):
        inside = [h for m, h in rows if m & t]
        if not inside or any(h & t for h in inside):
            continue
        if all(m & ~g for m, h in rows if not h & t for g in inside):
            return 'miss'
    if {m for m, _ in rows} == {0, 1, 2} and all(
            (h == 3 if m == 0 else not (h & (3-m))) for m, h in rows):
        return 'cross'
    return 'remaining'


def classify(rows):
    possible = masks(rows)
    if any(h not in possible for _, h in rows):
        return 'unrealizable'
    common = 3
    for _, h in rows:
        common &= h
    if not any(h == max(possible) and not (m & ~common) for m, h in rows):
        return 'extension'
    if compatible(rows, 3):
        return 'profile'
    if any(all(bool(m & t) != bool(h & t) for m, h in rows) for t in (1, 2, 3)):
        return 'kernel'
    if strict_certificate(rows) is not None:
        return 'strict'
    return obstruction(rows)


def key(rows):
    return '/'.join(''.join(str(b) for a, b in sorted(rows) if a == m) or '-'
                    for m in range(4))


# Additional fixed images for ten supports. Each certificate gives the three
# internal bits, the barred flag, the low flag, the P set and a truth table.
# In the last column we encode B by its Boolean function of P and hit P.
EXAMPLES = {
    "03/0/-/1": (4, False, False, 3, 8),
    "03/1/-/0": (1, False, False, 3, 4),
    "03/3/-/0": (2, False, False, 3, 4),
    "13/02/2/-": (0, True, True, 3, 1),
    "13/2/2/-": (0, False, True, 2, 1),
    "3/-/2/02": (0, True, False, 3, 5),
    "3/02/2/-": (0, True, False, 3, 1),
    "3/1/2/2": (1, True, False, 3, 5),
    "3/12/2/-": (1, True, False, 3, 1),
    "3/2/2/1": (2, True, False, 3, 9),
}


def template(bits, barred, low, p, f, *, as_frame=False):
    kinds = (0, 1) if barred else (0,)
    # 0 mark, 1 unmarked, one T per kind, then exterior rows
    bulk = range(2, 2+len(kinds))
    outside = product((0, 1), (None, 0) if low else (None,))
    core = [{i for i in (0, 1) if bits >> i & 1}, {0} if bits & 4 else set()]
    core.extend({0} if b else set() for b in kinds)
    edges = [row | {i for i in bulk if x or not barred or i != 2}
             for x, row in enumerate(core)]
    edges.extend(({0, 1} if bit else {1}) | {i for i in bulk if kinds[i-2] != miss}
                 for bit, miss in outside)
    for row in edges:
        row.update(range(bulk.stop, len(edges)))
    membership = []
    for i, row in enumerate(edges):
        a = p >> i & 1
        hit = any(p >> j & 1 for j in row)
        membership.append(a + 2*(f >> (2*a+hit) & 1))
    if as_frame:
        return edges, membership
    return frozenset((membership[i], union(membership[j] for j in row))
                     for i, row in enumerate(edges))


def one_letter():
    tables = set()
    for truth in product((0, 1), repeat=4):
        pool = [(a + 2*truth[2*a+x], x + 2*y) for a, x, y in product((0, 1), repeat=3)]
        assert len(set(pool)) == 8
        tables.update(s for s in subsets(pool) if s)
    # Independent enumeration by the functional dependency (P, hit P) -> B.
    assert tables == {r for r in subsets(list(product(range(4), repeat=2))) if r and
                      len({(m & 1, h & 1) for m, h in r}) ==
                      len({(m, h & 1) for m, h in r})}
    verdict = {rows: classify(rows) for rows in tables}
    for code, certificate in EXAMPLES.items():
        rows = template(*certificate)
        assert key(rows) == code and verdict[rows] == 'remaining'
        verdict[rows] = 'marked'
    counts = Counter(verdict.values())
    assert counts == dict(unrealizable=1144, extension=968, kernel=14, profile=171,
                          strict=39, miss=21, cross=4, marked=10, remaining=29)
    rest = sorted(key(rows) for rows, result in verdict.items() if result == 'remaining')
    print("One letter:", sorted(counts.items()), "total", len(verdict))
    print("Remaining tables:", " ".join(rest))
    # Non-nested local operands, including constants and complements.
    flat = [r for r in tables if len({m for m, _ in r}) == len({m & 1 for m, _ in r})]
    assert all(verdict[r] in {'profile', 'unrealizable', 'extension', 'kernel'} for r in flat)
    assert len(flat) == 960
    print(f"Flat dependence: {len(flat)} tables, all settled.")
    return counts


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    one_letter()
    profile_audit()
    target_audit()
    moments()
    marked_moments()
