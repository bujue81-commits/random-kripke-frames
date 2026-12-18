"""Two general sufficient criteria for repeated rows in finite images.

The probability proofs are in paper/ROW_CONSTRUCTIONS.md. Positive tests
here invoke those hand arguments. A failed search has no negative force.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
import json
from pathlib import Path
import sys

from colour_capacity import ALL, flip, key, sufficient, verdict
from test_assignments_audit import subsets, union


def validate(counts):
    if not counts or any(type(x) is not int or x < 0
                         for m, h in counts for x in (m, h)):
        raise ValueError("Use nonempty lists of nonnegative membership and hit masks.")
    if any(type(n) is not int or n < 1 for n in counts.values()):
        raise ValueError("Row demands must be positive integers.")


def closed(table):
    """Each hit mask is a union of membership masks."""
    return all(h == union(m for m, _ in table if not m & ~h) for _, h in table)


def unions(items):
    result = {0}
    for m in items:
        result |= {x | m for x in result}
    return result


def split_anchor(table):
    """Return a witness to the two-scale condition, or None."""
    full = union(m for m, h in table)
    if (0, full) not in table or not closed(table):
        return None
    for a in sorted({h for m, h in table if m == full and h and h != full}):
        if (a, a) not in table:
            continue
        v = {m for m, _ in table if m & ~a}
        if all((0, a | t) in table for t in unions(v) if t):
            return a
    return None


def word_counts(counts):
    """Exact numbers of interior and forbidden words, without listing words."""
    multiplicity = Counter()
    for (m, _), n in counts.items():
        if m:
            multiplicity[m] += n
    freq = Counter({0: 1})
    for m, n in multiplicity.items():
        new = freq.copy()
        for h, k in freq.items():
            new[h | m] += k*((1 << n)-1)
        freq = new
    full = union(multiplicity)
    inside = sum(k for h, k in freq.items() if (full, h) in counts)
    forbidden = sum(k for h, k in freq.items() if (0, h) not in counts)
    return inside, forbidden


def word_certificate(counts):
    """Fixed marks. At equality impose sensitivity and a nonzero allowed or forbidden word."""
    validate(counts)
    full = union(m for m, _ in counts)
    if not full or (0, full) not in counts or not closed(counts):
        return False
    a, b = word_counts(counts)
    if not b or a < b:
        return False
    if a > b:
        return True
    masks = {m for m, _ in counts if m}
    # Some mark must be distinguishable from ordinary columns, which
    # both families always miss. The all-zero word alone fails here.
    if not any(h and ((full, h) in counts or (0, h) not in counts)
               for h in unions(masks)):
        return False
    for m in masks:
        # An essential-bit witness never needs another copy of that bit's mask.
        if not any(((src, h) in counts) != ((src, h | m) in counts)
                   for h in unions(masks - {m}) for src in (full, 0)):
            return False
    return True


def word_free(table):
    """A distribution-free version. All forbidden words are interior words."""
    full = union(m for m, _ in table)
    return (all((0, h) in table or (full, h) in table for h in unions({m for m, _ in table}))
            and word_certificate(dict.fromkeys(table, 1)))


def pair_method(table):
    """Additional two-test arguments. Call after the previous sieve."""
    if not table <= set(ALL):
        return None
    for t in (table, flip(table)):
        o, x, y, z = ({h for m, h in t if m == i} for i in range(4))
        if not x or not y or 3 not in o:
            continue
        if (o <= {0, 3} and x | z <= {0, 2} and 2 in x | z
                and 3 in y and (o | y) & {0, 2}):
            return 'dense second set'
        if o != {3}:
            continue
        if z == {1, 2}:
            return 'growing marks'
        if x <= {0, 2} and y <= {0, 1} and z <= {0}:
            return 'two squares'
        if x == {0} and y <= {0, 1} and z == {1}:
            return 'one silent side'
        if x == {0, 2} and y == {1} and z == {1}:
            return 'overlapping sets'
    return None


EXCLUDED = {'two squares', 'one silent side'}


def decision(counts):
    validate(counts)
    table = frozenset(counts)
    if not closed(table):
        return 'zero', 'inconsistent hit'
    if table <= set(ALL):
        old = sufficient(counts)
        if old is not None:
            return ('positive' if old else 'zero'), 'previous sieve'
    if split_anchor(table) is not None:
        return 'positive', 'two scales'
    extra = pair_method(table)
    if extra:
        return ('zero' if extra in EXCLUDED else 'positive'), extra
    if word_certificate(counts):
        return 'positive', 'fixed marks'
    return 'unknown', 'no conclusion'


def read_code(code):
    table = frozenset((m, int(h)) for m, slot in enumerate(code.split('/'))
                      if slot != '-' for h in slot)
    assert key(table) == code
    return table


def current_rows():
    root = Path(__file__).with_name('results')
    canonical = (root/'two_test_residual.txt').read_text(encoding='utf-8').splitlines()
    earlier = {s for code in canonical for t in [read_code(code)] for s in (t, flip(t))}
    assert len(canonical) == 514 and len(earlier) == 981
    assert all(verdict(t) == 'open' for t in earlier)
    labels = {}
    for t in sorted(earlier, key=key):
        a, b = split_anchor(t) is not None, word_free(t)
        # Independent two-bit descriptions for the overlap count.
        assert a == any((3, i) in t and (i, i) in t for i in (1, 2))
        assert b == ({(3, 1), (3, 2)} <= t and ((0, 0) in t or (3, 0) in t))
        assert a == (split_anchor(flip(t)) is not None)
        assert b == word_free(flip(t))
        labels[t] = 'both' if a and b else 'two scales' if a else 'fixed marks' if b else 'open'
        if a or b:
            for n in (1, 2, 7):
                assert decision(dict.fromkeys(t, n))[0] == 'positive'
    reduced = {min(key(t), key(flip(t))): v for t, v in labels.items()}
    return labels, reduced


def marked_layout(counts, a):
    """Check the finite-coordinate requirements for the two-scale proof."""
    validate(counts)
    assert a == split_anchor(frozenset(counts))
    rows = [r for r in sorted(counts) for _ in range(counts[r])]
    v = {i for i, (m, _) in enumerate(rows) if m & ~a}
    w = {i for i, (m, h) in enumerate(rows) if not m & ~a and h & ~a}
    f = set(range(len(rows))) - v - w
    assert v and f
    for i, (_, h) in enumerate(rows):
        out = {j for j, (m, _) in enumerate(rows) if not m & ~h}
        assert union(rows[j][0] for j in out) == h
        assert not (i in f and out & v)
        assert not (i in w and not out & v)
    for h in unions({rows[i][0] for i in v}):
        if h:
            assert (0, h | a) in counts


def brute_words(counts):
    masks = [m for (m, _), n in counts.items() if m for _ in range(n)]
    full = union(masks)
    inside, forbidden = set(), set()
    for w in range(1 << len(masks)):
        h = union(m for i, m in enumerate(masks) if w >> i & 1)
        if (full, h) in counts:
            inside.add(w)
        if (0, h) not in counts:
            forbidden.add(w)
    assert word_counts(counts) == (len(inside), len(forbidden))
    if len(inside) == len(forbidden) and word_certificate(counts):
        assert (inside | forbidden) - {0}
        for i in range(len(masks)):
            assert any(w ^ (1 << i) not in family
                       for family in (inside, forbidden) for w in family)


def audit():
    labels, reduced = current_rows()
    print("Ordered:", sorted(Counter(labels.values()).items()))
    print("Up to exchange:", sorted(Counter(reduced.values()).items()))
    print("Further unit-demand certificates:",
          sum(word_certificate(dict.fromkeys(t, 1)) for t, g in labels.items() if g == 'open'))
    assert Counter(labels.values()) == {'both': 120, 'two scales': 356,
                                        'fixed marks': 27, 'open': 478}
    assert Counter(reduced.values()) == {'both': 66, 'two scales': 180,
                                         'fixed marks': 18, 'open': 250}
    for t in labels:
        brute_words(dict.fromkeys(t, 1))
        a = split_anchor(t)
        if a:
            marked_layout({r: 1+(3*r[0]+r[1]) % 4 for r in t}, a)
    rest = sorted(code for code, group in reduced.items() if group == 'open')
    path = Path(__file__).with_name('results')/'two_test_after_anchors.txt'
    assert path.read_text(encoding='utf-8').splitlines() == rest


def near_overlaps():
    """Check the equality case of the near-overlap bound on small families.

    The two word families need not agree. Ordinary coordinates in each
    candidate must be zero, even on the forbidden exterior patterns.
    """
    checked = 0
    for marks in (1, 2):
        k = marks+2
        initial = tuple(range(marks))
        families = list(subsets(range(1 << marks)))
        for a, b in product(families, repeat=2):
            if not a or len(a) != len(b) or not ((a | b) - {0}):
                continue
            if not all(any((w ^ (1 << i)) not in group for group in (a, b) for w in group)
                       for i in initial):
                continue
            active = {i for i in initial if any(w >> i & 1 for w in a | b)}
            for d in range(k):
                for second in permutations(range(d, k+d), marks):
                    def extend(group):
                        return {sum(1 << j for i, j in enumerate(second) if w >> i & 1)
                                for w in group}
                    common = ((1 << k)-1) ^ ((1 << d)-1)
                    def pairs(group):
                        return sum(not ((u ^ v) & common)
                                   for u in group for v in extend(group))
                    bound = len(a)*(1 << d)
                    ia, ib = pairs(a), pairs(b)
                    assert max(ia, ib) <= bound
                    if ia == ib == bound:
                        assert d == 0 and {second[i] for i in active} == active
                    checked += 1
    print("Near-overlap checks:", checked)


def first_moments():
    # One distinguished point, two interior choices and two exterior choices.
    # The internal mark row is all zero. Check means against full enumeration.
    tested = 0
    for n in range(2, 5):
        counts = Counter()
        for rows in product(range(1 << n), repeat=n):
            for k in range(2, n+1):
                mask = (1 << k)-1
                if rows[0] & mask:
                    continue
                active = {row & mask for row in rows[1:k]}
                external = {row & mask for row in rows[k:]}
                for a in (frozenset([1]), frozenset([0, 1])):
                    for b in (frozenset([0]), frozenset([0, 1])):
                        if active <= a and not external & b:
                            counts[k, len(a), len(b)] += 1
        for k, a, b in product(range(2, n+1), (1, 2), (1, 2)):
            expected = Fraction(a**(k-1), 2**(k*k))*(1-Fraction(b, 2**k))**(n-k)
            assert Fraction(counts[k, a, b], 2**(n*n)) == expected
            tested += 1
    print("Fixed-candidate probabilities through order four:", tested)


def examples():
    # The kernel table. Both families have just the all-zero word.
    assert not word_certificate({(1, 0): 1, (0, 1): 1})
    assert not word_certificate({(1, 0): 6, (0, 1): 1})
    # A change in the number of copies can affect the marked criterion.
    special = {(3, 0): 2, (3, 1): 1, (1, 0): 4, (2, 0): 1, (0, 3): 1, (0, 0): 2}
    assert word_counts(special) == (16, 16) and word_certificate(special)
    special[2, 0] = 2
    assert word_counts(special) == (16, 18) and not word_certificate(special)
    # Genuine d-column instances. Every bit is used by a singleton mask.
    for d in range(3, 8):
        u = (1 << d)-1
        a = u-1
        x = {(u, a), (a, a), (0, u), (1, 0), (1, 1), (2, 1)}
        x.update((1 << i, 0) for i in range(d))
        assert split_anchor(x) == a
        marked_layout(dict.fromkeys(x, 3), a)
        y = {(u, 0), (0, u)}
        y.update((1 << i, 0) for i in range(d))
        y.update((u, 1 << i) for i in range(d))
        y.update((0, h) for h in range(1, u) if h.bit_count() >= 2)
        counts = dict.fromkeys(y, 2)
        assert word_free(y) and word_certificate(counts)
        assert word_counts(counts) == (1+3*d, 1+3*d)
    print("Kernel, finite multiplicities and three- through seven-test examples passed.")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    if len(sys.argv) == 3 and sys.argv[1] == '--query':
        rows = json.loads(sys.argv[2])
        counts = Counter()
        for m, h, n in rows:
            if type(n) is not int or n <= 0:
                raise ValueError("Use positive integer demands.")
            counts[m, h] += n
        outcome, rule = decision(counts)
        print(json.dumps({'outcome': outcome, 'rule': rule}))
        return
    if len(sys.argv) != 1:
        raise ValueError("Use --query with a JSON array of [membership, hit, demand] triples.")
    audit()
    near_overlaps()
    first_moments()
    examples()


if __name__ == '__main__':
    main()
