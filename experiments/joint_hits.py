"""Synchronized hits for any finite alphabet and three-colour partitions.

Asymptotic claims are hand proofs in JOINT_HITS.md. A returned box lists
upper bounds on required multiplicities. Missing entries have no bound.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import json
import sys

from pair_capacity import boxes, subsumes
from palette_capacity import guarded_witness, solve_linear, validate
from test_assignments_audit import subsets, union

RESULTS = Path(__file__).with_name('results')


def bits(m):
    while m:
        yield m & -m
        m &= m-1


def maximal(masks):
    return sorted(a for a in masks if not any(a != b and a & b == a for b in masks))


@lru_cache(maxsize=None)
def load_minimum(silent, visible):
    """Minimize total visible weight with one unit of silent weight.

    Called only when every attribute outside the visible union belongs to
    every silent mask. The answer is a rational in [0, infinity).
    """
    full = union(silent | visible)
    if full in silent:
        return Fraction(0)
    p, q = maximal(silent), maximal(visible)
    attrs = tuple(bits(union(visible)))
    assert all(m | union(visible) == full for m in p)
    # Matching lower and upper bounds by summing the attribute inequalities.
    if (union(visible) in q and all((full ^ i) in p for i in attrs)):
        return Fraction(1, len(attrs))
    best = None
    for a in range(1, min(len(p), len(attrs))+1):
        for b in range(1, min(len(q), len(attrs)+1-a)+1):
            for left, right in product(combinations(p, a), combinations(q, b)):
                if union(left+right) != full:
                    continue
                rows = [[int(bool(i & m)) for m in left+right] for i in attrs]
                for selected in combinations(rows, a+b-1):
                    v = solve_linear([[1]*a+[0]*b, *selected], [1]*(a+b))
                    if v is None or min(v) < 0:
                        continue
                    cost = sum(v[a:])
                    if best is not None and cost >= best:
                        continue
                    if all(sum(x*y for x, y in zip(row, v)) >= 1 for row in rows):
                        best = cost
    assert best is not None
    return best


def joint_case(t):
    """Classify a nonempty exact support under the joint-hit guard."""
    full = union(m for m, _ in t)
    if any(h not in (0, full) for _, h in t):
        raise ValueError('Hits must be empty or equal to the union of memberships.')
    if all(h for _, h in t):
        return 'constant full hit', {}
    if (0, full) not in t:
        return 'no exterior full hit', None
    if not full:
        return 'empty union', {}
    p = frozenset(m for m, h in t if m and not h)
    q = frozenset(m for m, h in t if m and h)
    if union(q) == full:
        return 'visible cover', {}
    if (0, 0) not in t:
        return 'kernel', None
    if not q:
        proper = p-{full}
        if len(proper) > 1:
            return 'two omissions', None
        if proper:
            return 'one omission', {(next(iter(proper)), 0): 1}
        return 'independent', {}
    if any(m | union(q) != full for m in p):
        return 'two marks', None
    rho = load_minimum(p, q)
    if not rho:
        return 'full silent mask', {}
    if 2*rho > 1:
        return 'load too high', None
    cap = (rho.denominator // rho.numerator).bit_length()-1
    return 'finite load', {(0, 0): cap}


def joint_supports(d):
    yield frozenset({(0, 0)})
    for full in range(1, 1 << d):
        masks = [m for m in range(full+1) if m & full == m]
        for t in subsets(tuple(product(masks, (0, full)))):
            if union(m for m, _ in t) == full:
                yield t


def palette_supports():
    """Generate all nonempty partitions with at least one common hit."""
    for shared in (1, 2, 4):
        for t in subsets(tuple(product((1, 2, 4), [h for h in range(8) if h & shared]))):
            if t and not any(all(h & a for _, h in t) for a in (1, 2) if a < shared):
                yield t


def project(t, a):
    """Forget a common colour. On this support the projection is injective."""
    lo, hi = bits(7 ^ a)

    def compress(v):
        return int(bool(v & lo))+2*bool(v & hi)

    old = {(compress(m), compress(h)): (m, h) for m, h in t}
    assert len(old) == len(t)
    return tuple({old[r]: n for r, n in v.items()} for v in boxes(frozenset(old)))


def palette_case(t):
    full = union(m for m, _ in t)
    if any(m not in (1, 2, 4) or h > 7 for m, h in t):
        raise ValueError('Palette membership masks must be 1, 2 or 4 and hits at most 7.')
    if any(h & ~full for m, h in t):
        return 'absent colour', ()
    shared = [a for a in (1, 2, 4) if all(h & a for _, h in t)]
    if not shared:
        return 'no common colour', ()
    if not any(m in shared and h == full for m, h in t):
        return 'no safe full hit', ()
    if len(shared) == 1:
        return 'unique', project(t, shared[0])
    if len(shared) == 2:
        a = 7 ^ union(shared)
        if a & full and all((m == a) == (h & a == 0) for m, h in t):
            return 'kernel', ()
    return 'profile', ({},)


def add_option(opts, v):
    if not any(subsumes(w, v) for w in opts):
        opts[:] = [w for w in opts if not subsumes(v, w)]
        opts.append(v)


@lru_cache(maxsize=1)
def palettes():
    return tuple((tuple(sorted(t)), v) for t in palette_supports() for v in palette_case(t)[1])


@lru_cache(maxsize=3)
def compressed_palettes(k):
    return tuple((t, bounds) for t, bounds in palettes() if union(m for m, _ in t) == (1 << k)-1)


def relabel(t, bounds, masks):
    """Push a partition to membership masks. Merge counts on coincident rows."""
    preimages = {}
    for m, h in t:
        own = masks[m.bit_length()-1]
        hit = union(masks[j.bit_length()-1] for j in bits(h))
        preimages.setdefault((own, hit), []).append((m, h))
    limits = {r: sum(bounds[q] for q in p) for r, p in preimages.items()
              if all(q in bounds for q in p)}
    return frozenset(preimages), limits


def pattern_options(t):
    masks = sorted({m for m, _ in t})
    if len(masks) > 3:
        raise ValueError('At most three distinct memberships are allowed.')
    out = []
    for p, bounds in compressed_palettes(len(masks)):
        s, v = relabel(p, bounds, masks)
        if s == t:
            add_option(out, v)
    return tuple(out)


def options(mode, t):
    if mode == 'palette':
        return palette_case(t)[1]
    if mode == 'patterns':
        return pattern_options(t)
    if mode != 'joint':
        raise ValueError('Choose joint, palette or patterns.')
    v = joint_case(t)[1]
    return () if v is None else (v,)


def admits(opts, counts):
    return any(all(counts[r] <= b for r, b in v.items()) for v in opts)


def row_query(mode, rows):
    counts = Counter()
    for m, h, n in rows:
        if type(n) is not int or n <= 0:
            raise ValueError('Use positive integer demands.')
        counts[m, h] += n
    validate(counts)
    opts = options(mode, frozenset(counts))
    return {'result': 'positive' if admits(opts, counts) else 'zero',
            'alternatives': [[[m, h, b] for (m, h), b in sorted(v.items())] for v in opts]}


def grouped(masks):
    by_support = {}
    for t, bounds in compressed_palettes(len(masks)):
        s, v = relabel(t, bounds, masks)
        add_option(by_support.setdefault(s, []), v)
    return by_support


def pattern_tables(d):
    for k in range(1, 4):
        for masks in combinations(range(1 << d), k):
            for t, alternatives in grouped(masks).items():
                for v in alternatives:
                    yield tuple(sorted(t)), v


@lru_cache(maxsize=3)
def joint_tables(d):
    return tuple((tuple(sorted(t)), v) for t in joint_supports(d) for v in options('joint', t))


def query(mode, tests, formula):
    if (not isinstance(tests, (list, tuple)) or len(tests) not in (1, 2, 3)
            or mode == 'palette' and len(tests) != 3):
        raise ValueError('List one to three tests, exactly three in palette mode.')
    if mode not in ('patterns', 'palette', 'joint'):
        raise ValueError('Choose joint, palette or patterns.')
    d = len(tests)

    def tables():
        if mode == 'palette':
            return palettes()
        if mode == 'joint':
            return joint_tables(d)
        return pattern_tables(d)

    w = guarded_witness(tests, formula, tables, list)
    if w:
        counts = Counter((m, h) for m, h, _ in w['rows'])
        assert admits(options(mode, frozenset(counts)), counts)
    return {'valid_under_guard_in_draft': w is None, 'witness': w}


def family(r):
    """One distinguished attribute plus r other attributes, a logarithmic cap."""
    u = (2 << r)-1
    t = {(0, 0), (0, u), (u-1, u)}
    t.update((u ^ (1 << i), 0) for i in range(1, r+1))
    return frozenset(t)


def same_options(a, b):
    return all(any(subsumes(y, x) for y in b) for x in a) and all(
        any(subsumes(x, y) for x in a) for y in b)


def bound_kind(opts):
    if not opts:
        return 'zero'
    if any(not o for o in opts):
        return 'free'
    return 'limited'


def verify_overlaps():
    # Every erased colour must actually occur. Only then can projections
    # onto the remaining two columns serve as alternative certificates.
    comparisons = 0
    for t in palette_supports():
        for a in bits(union(m for m, _ in t)):
            if all(h & a for m, h in t):
                assert same_options(options('palette', t), project(t, a))
                comparisons += 1
    two = 0
    for t in joint_supports(2):
        assert same_options(options('joint', t), boxes(t))
        two += 1
    covered = {t: v for k in range(1, 4) for masks in combinations(range(4), k)
               for t, v in grouped(masks).items()}
    patterns = 0
    for t in subsets(tuple(product(range(4), repeat=2))):
        if t and len({m for m, h in t}) <= 3:
            assert same_options(covered.get(t, ()), boxes(t)), t
            patterns += 1
    print('Compared projections, joint pairs, pattern pairs:', comparisons, two, patterns)
    return comparisons, two, patterns


def verify_load():
    for r in range(1, 66):
        t = family(r)
        c = r.bit_length()-1
        opts = options('joint', t)
        counts = dict.fromkeys(t, 7)
        if c:
            assert opts == ({(0, 0): c},)
            counts[0, 0] = c
            assert admits(opts, counts)
        counts[0, 0] = c+1
        assert not admits(opts, counts)
    # Exercise the exact LP away from the closed-form family.
    assert load_minimum(frozenset([3, 5, 9]), frozenset([14])) == Fraction(2, 3)
    assert load_minimum(frozenset([7, 11, 13]), frozenset([6, 10, 12])) == Fraction(1, 2)
    assert load_minimum(frozenset([3, 5]), frozenset([2, 4])) == 1
    print('Exact loads and the logarithmic family through 65 other attributes passed.')


def formula_checks():
    def both(*xs):
        f = xs[-1]
        for x in reversed(xs[:-1]):
            f = ('and', x, f)
        return f

    def some(a):
        return ('not', ('U', ('not', a)))

    letters = ('p', 'q', 'r')

    def row(m, h):
        return both(*(a if (m | (h << 3)) >> i & 1 else ('not', a)
                      for i, a in enumerate(letters+tuple(('dia', a) for a in letters))))

    def support(t):
        rows = [row(*r) for r in sorted(t)]
        allowed = ('not', both(*[('not', r) for r in rows]))
        return both(('U', allowed), *map(some, rows))

    # Exact support AB, AC, BC. The first two are silent, the third sees all.
    base = support(family(2))
    assert query('joint', letters, ('not', base))['witness']
    extra = both(some(both(row(0, 0), 's')), some(both(row(0, 0), ('not', 's'))))
    assert not query('joint', letters, ('not', both(base, extra)))['witness']
    parts = frozenset({(1, 7), (2, 7), (4, 7)})
    assert query('palette', letters, ('not', support(parts)))['witness']
    assert not query('palette', letters, ('not', both('p', 'q')))['witness']
    assert query('patterns', letters, ('not', both('p', 'q', 'r')))['witness']
    print('Guarded formula examples including one versus two silent outside points passed.')


def report():
    from math import comb
    joint, palette, pat = Counter(), Counter(), Counter()
    pending = set()
    for t in joint_supports(3):
        k = bound_kind(options('joint', t))
        joint[k] += 1
        if len({m for m, _ in t}) <= 3 and k != 'zero':
            pending.add(t)
    for t in palette_supports():
        palette[bound_kind(options('palette', t))] += 1
    palette['zero'] += (1 << 24)-1-sum(palette.values())
    overlap = 0
    for k in range(1, 4):
        for masks in combinations(range(8), k):
            for t, v in grouped(masks).items():
                pat[bound_kind(v)] += 1
                full = union(masks)
                if all(h in (0, full) for m, h in t):
                    assert same_options(options('joint', t), v)
                    pending.remove(t)
                    overlap += 1
    assert not pending
    pat['zero'] = sum(comb(8, k)*255**k for k in range(1, 4))-sum(pat.values())
    return {'joint': dict(joint), 'palette': dict(palette), 'patterns': dict(pat),
            'positive joint and patterns': overlap}


def incoming_check():
    """For a fixed initial core, count T and W directly on all four-point frames."""
    from math import comb
    n = 4
    counts = Counter()
    for rows in product(range(1 << n), repeat=n):
        for k in (1, 2, 3):
            core = (1 << k)-1
            if any(h & core for h in rows[:k]):
                continue
            t = [i for i, h in enumerate(rows) if not h & core]
            w = sum(all(not (rows[i] >> j & 1) for i in t) for j in range(n) if j not in t)
            counts[k, len(t)-k, w] += 1
    for k in (1, 2, 3):
        for f in range(n-k+1):
            s = k+f
            for w in range(n-s+1):
                # First expose the n by k rectangle, then T into the complement.
                expected = (comb(n-k, f)*((1 << k)-1)**(n-s)
                            * comb(n-s, w)*((1 << s)-1)**(n-s-w)
                            * (1 << (n*(n-k)-s*(n-s))))
                assert counts[k, f, w] == expected
    print('Incoming sets checked on all 65,536 four-point frames.')


def audit():
    values = report()
    assert values == json.loads((RESULTS/'joint_hits.json').read_text('utf-8'))
    print('Three tests:', values)
    assert verify_overlaps() == (11520, 253, 14910)
    for t in joint_supports(3):
        if joint_case(t)[0] == 'finite load':
            p = frozenset(m for m, h in t if m and not h)
            q = frozenset(m for m, h in t if m and h)
            assert load_minimum(p, q) == Fraction(1, 2)
            assert joint_case(t)[1] == {(0, 0): 1}
    assert Counter(joint_case(t)[0] for t in joint_supports(3))['finite load'] == 24
    verify_load()
    incoming_check()
    formula_checks()


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    if len(sys.argv) == 1:
        audit()
    elif len(sys.argv) == 4 and sys.argv[1] in ('--rows', '--query'):
        mode = sys.argv[2]
        data = json.loads(sys.argv[3])
        result = (row_query(mode, data) if sys.argv[1] == '--rows'
                  else query(mode, data['tests'], data['formula']))
        print(json.dumps(result))
    else:
        raise ValueError('Use --rows or --query, then joint, palette or patterns, then JSON.')


if __name__ == '__main__':
    main()
