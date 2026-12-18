"""Exact support decisions for the three hit levels in THREE_LEVELS.md.

The asymptotic arguments are hand proofs. The finite audit includes both
critical rate equalities. A box bounds demands on the indicated rows only.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb
import json
import sys

from joint_hits import (RESULTS, admits, bound_kind, grouped, load_minimum,
                        same_options, subsets, union, validate)
from palette_capacity import fractional_cover, guarded_witness
from pair_capacity import boxes as pair_boxes


def rate_sign(tau, c, q):
    """Sign of the optimized exponent, by an integer comparison."""
    assert tau >= 1 and c >= 0 and q >= 1
    a, b = tau.numerator, tau.denominator
    u = Fraction(1, 1 << c)
    d = 1 - Fraction(1, 1 << q)
    if tau*d <= u:
        return 1
    lhs = (a+b)**(a+b)*u**a
    rhs = (u+d)**(a+b)*a**a*b**b
    return int(lhs > rhs)-int(lhs < rhs)


def max_q(tau, c):
    if not c and tau == 1:
        return None
    lo, hi = 0, 1
    while rate_sign(tau, c, hi) >= 0:
        lo, hi = hi, 2*hi
    while hi-lo > 1:
        q = (lo+hi)//2
        if rate_sign(tau, c, q) < 0:
            hi = q
        else:
            lo = q
    return lo


def split(t):
    hits = {h for _, h in t}
    if len(hits) != 3 or 0 not in hits:
        raise ValueError('Require exactly three hits, including zero.')
    a, j = sorted(hits-{0})
    b = j ^ a
    if a & ~j or union(m for m, _ in t) != j:
        raise ValueError('Require a proper intermediate hit and the full membership union.')
    if any((h == 0 and m & a) or (h == a and m) for m, h in t):
        raise ValueError('Silent points omit A, intermediate points have no memberships.')
    p = frozenset(m for m, h in t if m and not h)
    x = frozenset(m for m, h in t if m and h == j and not m & b)
    z = frozenset(m for m, h in t if m & b and h == j)
    return a, b, j, p, x, z


def distribute(rows, total):
    """Maximal coordinate boxes for positive counts with a common bound."""
    if total is None:
        yield {}
    else:
        for cuts in combinations(range(1, total), len(rows)-1):
            ends = (0, *cuts, total)
            yield {r: ends[i+1]-ends[i] for i, r in enumerate(rows)}


def fixed_budget(a, b, p, z):
    # At unit total weight only full-A labels can occupy a positive fraction
    # of the points outside P which receive no edges from P.
    eligible = frozenset(m & b for m in z if m & a == a)
    covered = union(eligible)
    usable = frozenset(m for m in p if m | covered == b)
    if not usable:
        return ()
    if b in usable:
        return ({},)
    load = load_minimum(usable, eligible)
    if 2*load > 1:
        return ()
    return ({(0, a): (load.denominator//load.numerator).bit_length()-1},)


def solve(t):
    a, b, j, p, x, z = split(t)
    has_zero = (0, 0) in t
    if (0, j) not in t or union(x) != a:
        return 'inconsistent', ()
    if union(z) & b == b:
        return 'visible cover', ({},)
    if not z:
        if p == {b}:
            return 'lower profile', ({},)
        if not has_zero and a in x and b in p and len(p) == 2:
            return 'single omission', ({(next(iter(p-{b})), 0): 1},)
        return 'independent exclusion', ()
    if any(m | (union(z) & b) != b for m in p):
        return 'two marks', ()
    if not has_zero and a in x:
        return 'fixed budget', fixed_budget(a, b, p, z)
    if p != {b}:
        return 'missing top bit', ()
    tau = fractional_cover(a, x)
    assert tau is not None
    rows = [(m, j) for m in sorted(z)]
    out = []
    for c in (range(1, 4) if has_zero else [0]):
        limit = max_q(tau, c)
        if limit is not None and limit < len(rows):
            continue
        if has_zero and c < 3 and limit == max_q(tau, c+1):
            continue
        for v in distribute(rows, limit):
            if c:
                v[0, 0] = c
            out.append(v)
    return 'rate', tuple(out)


def row_query(rows):
    counts = Counter()
    for m, h, n in rows:
        if type(n) is not int or n <= 0:
            raise ValueError('Demands must be positive integers.')
        counts[m, h] += n
    validate(counts)
    case, opts = solve(frozenset(counts))
    return {'case': case, 'result': 'positive' if admits(opts, counts) else 'zero',
            'alternatives': [[[m, h, b] for (m, h), b in sorted(v.items())] for v in opts]}


def level_supports(d):
    for j in range(1, 1 << d):
        masks = [m for m in range(j+1) if m & j == m]
        for a in masks[1:-1]:
            b = j ^ a
            silent = [(m, 0) for m in masks if m & b == m]
            for low in subsets(silent):
                if not low:
                    continue
                for high in subsets([(m, j) for m in masks]):
                    if high and union(m for m, _ in low | high) == j:
                        yield low | high | {(0, a)}


@lru_cache(maxsize=2)
def candidates(d):
    return tuple((tuple(sorted(t)), v) for t in level_supports(d) for v in solve(t)[1])


def query(tests, formula):
    if not isinstance(tests, (list, tuple)) or len(tests) not in (2, 3):
        raise ValueError('List two or three operands for this formula search.')
    w = guarded_witness(tests, formula, lambda: candidates(len(tests)), list)
    if w:
        counts = Counter((m, h) for m, h, _ in w['rows'])
        assert admits(solve(frozenset(counts))[1], counts)
    return {'valid_under_three_level_guard_in_draft': w is None, 'witness': w}



def report():
    kinds = Counter()
    limited = Counter()
    for t in level_supports(3):
        case, v = solve(t)
        kinds[bound_kind(v)] += 1
        if bound_kind(v) == 'limited':
            limited[case] += 1
    return {'three tests': dict(kinds), 'limited': dict(limited)}


def overlaps():
    small = {}
    two = three = 0
    for t in level_supports(2):
        assert same_options(solve(t)[1], pair_boxes(t))
        two += 1
    for t in level_supports(3):
        masks = tuple(sorted({m for m, _ in t}))
        if len(masks) <= 3:
            if masks not in small:
                small[masks] = grouped(masks)
            assert same_options(solve(t)[1], small[masks].get(t, ()))
            three += 1
    return two, three


def rate_checks():
    from math import log
    critical = set()
    for tau in sorted({Fraction(i, j) for j in range(1, 10) for i in range(j, 4*j+1)}):
        for c in range(6):
            limit = max_q(tau, c)
            for q in range(1, 13):
                sign = rate_sign(tau, c, q)
                assert (sign >= 0) == (limit is None or q <= limit)
                u, d = 2.**-c, 1-2.**-q
                l = max(1/d, (1+tau)/(d+u))
                v = l*u
                g = 1+log(l)-d*l
                if v < tau:
                    g -= tau*log(tau/v)-tau+v
                assert sign == int(g > 1e-10)-int(g < -1e-10)
                if not sign:
                    critical.add((tau, c, q))
                if tau == 1 and c:
                    assert (sign >= 0) == (c+q <= 4)
    assert critical == {(1, 2, 2), (2, 2, 1)}
    for c, q in product(range(1, 6), repeat=2):
        rows = [(0, 0, c), (0, 1, 5), (0, 7, 9), (6, 0, 3), (1, 7, 7), (2, 7, q)]
        assert (row_query(rows)['result'] == 'positive') == (c+q <= 4)
        rows = [(0, 0, c), (0, 3, 1), (0, 15, 1), (12, 0, 1),
                (1, 15, 1), (2, 15, 1), (4, 15, q)]
        assert (row_query(rows)['result'] == 'positive') == (rate_sign(2, c, q) >= 0)
    # Only a Z mask carrying all A can have positive weight here.
    base = [(0, 15, 1), (6, 0, 1), (10, 0, 1), (1, 15, 1)]
    for e, z in product((1, 2), (12, 13)):
        rows = base+[(0, 1, e), (z, 15, 1)]
        assert (row_query(rows)['result'] == 'positive') == (e == 1 and z == 13)
    assert max_q(Fraction(3, 2), 0) == 4
    print('Rate, both critical values, and the full-A budget checks passed.')


def rectangle_check():
    """Exact count at fixed disjoint P,C,Z, for every size on four points."""
    n = 4
    for k in range(1, n):
        for q in range(1, n-k+1):
            for c in range(n-k-q+1):
                s = k+c+q
                p = (1 << k)-1
                z = ((1 << q)-1) << (k+c)
                freq = Counter()
                for rows in product(range(1 << n), repeat=n):
                    if any(h & (p | z) for h in rows[:k+c]):
                        continue
                    if any(h & z and not h & p for h in rows[s:]):
                        continue
                    w = sum(all(not (h >> j & 1) for h in rows[:k+c]) for j in range(s, n))
                    freq[w] += 1
                r = n-s
                free = n*n-(k+c)*(k+q)-r*(2*k+c+q)
                for m in range(r+1):
                    expected = (1 << free)*((1 << (k+q))-(1 << q)+1)**r
                    expected *= comb(r, m)*((1 << (k+c))-1)**(r-m)
                    assert freq[m] == expected
    print('Checked the two exterior tests on all 65,536 directed frames of order four.')


def window_formula(c, q, prefix, basic=False):
    """A stand-alone formula for the six rows. No implicit guard needed."""
    if c not in (1, 2, 3) or q not in (1, 2, 3):
        raise ValueError('This encoding uses up to three distinct tags per row.')

    def fold(op, items):
        a, *rest = items
        for b in rest:
            a = (op, a, b)
        return a

    def everywhere(a):
        return ('not', ('dia', ('dia', ('not', a)))) if basic else ('U', a)

    def exists(a):
        return ('not', everywhere(('not', a)))

    letters = tuple(prefix+a for a in 'pqr')
    terms = letters+tuple(('dia', a) for a in letters)

    def row(m, h):
        return fold('and', [a if (m | (h << 3)) >> i & 1 else ('not', a)
                            for i, a in enumerate(terms)])

    s, t = prefix+'s', prefix+'t'
    tags = [('and', s, t), ('and', s, ('not', t)), ('not', s)]
    rows = [(0, 0, c), (0, 1, 1), (0, 7, 1), (6, 0, 1), (1, 7, 1), (2, 7, q)]
    want = [everywhere(fold('or', [row(m, h) for m, h, _ in rows]))]
    for m, h, demand in rows:
        a = row(m, h)
        if demand == 1:
            want.append(exists(a))
        else:
            want.extend(exists(('and', a, tag)) for tag in tags[:demand])
    return fold('and', want)


def windows(basic):
    return {'A': window_formula(1, 3, 'a_', basic),
            'B': window_formula(2, 2, 'b_', basic)}


def window_checks():
    def inspect(a):
        if isinstance(a, str):
            return {a}, 0, False
        data = [inspect(b) for b in a[1:]]
        return (set.union(*(d[0] for d in data)),
                max(d[1] for d in data)+int(a[0] == 'dia'),
                a[0] == 'U' or any(d[2] for d in data))

    for basic in (False, True):
        a, b = [inspect(f) for f in windows(basic).values()]
        assert not a[0] & b[0] and len(a[0]) == len(b[0]) == 5
        assert a[1:] == b[1:] == ((3, False) if basic else (1, True))
    for c, q in ((1, 3), (2, 2), (3, 1), (2, 3)):
        f = window_formula(c, q, '')
        w = query(('p', 'q', 'r'), ('not', f))['witness']
        assert bool(w) == (c+q <= 4)
        if w:
            counts = Counter((m, h) for m, h, _ in w['rows'])
            assert set(counts) == {(0, 0), (0, 1), (0, 7), (6, 0), (1, 7), (2, 7)}
            assert counts[0, 0] == c and counts[2, 7] == q
    # At tau=1 and ell*u <= 1 the exponent is h + log(b).
    def terms(c, q, ell):
        u = Fraction(1, 2**c)
        d = 1-Fraction(1, 2**q)
        assert ell*u <= 1
        return 2-ell*(d+u), u*ell**2

    assert terms(1, 3, 1) == (Fraction(5, 8), Fraction(1, 2))
    assert terms(1, 3, 2) == (Fraction(-3, 4), 2)
    assert terms(1, 3, Fraction(3, 2)) == (Fraction(-1, 16), Fraction(9, 8))
    assert terms(2, 2, 2) == (0, 1)
    assert terms(3, 1, 2) == (Fraction(3, 4), Fraction(1, 2))
    assert terms(3, 1, 4) == (Fraction(-1, 2), 2)
    print('Disjoint formula alphabets, depths, tag counts and six rate values passed.')


def audit():
    values = report()
    assert values == json.loads((RESULTS/'three_levels.json').read_text('utf-8'))
    print(values)
    assert overlaps() == (68, 540)
    print('All 68 two-test and 540 three-membership overlap checks passed.')
    rate_checks()
    rectangle_check()
    window_checks()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    if len(sys.argv) == 1:
        audit()
    elif len(sys.argv) == 3 and sys.argv[1] == '--windows' and sys.argv[2] in ('basic', 'global'):
        print(json.dumps(windows(sys.argv[2] == 'basic')))
    elif len(sys.argv) == 3 and sys.argv[1] in ('--rows', '--query'):
        data = json.loads(sys.argv[2])
        result = row_query(data) if sys.argv[1] == '--rows' else query(data['tests'], data['formula'])
        print(json.dumps(result))
    else:
        raise ValueError('Use --rows or --query followed by JSON, or --windows basic|global.')
