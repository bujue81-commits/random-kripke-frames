"""All formulas with two local tests, assuming the hand probability proofs.

Read paper/PAIR_CAPACITY.md. An exact support can have several incomparable
maximal capacity vectors. A missing bound means arbitrarily many fixed copies.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, factorial
import json
import sys

from palette_capacity import (ALL, RESULTS, bounded_row, capacity, fields, flip,
                              key, kind, read_code, subsets, table_witness, validate)


def residual(t):
    """Return oriented X,Y hit lists, the number of optional silent sites and Y."""
    side = 2 if (3, 1) in t else 1
    o, x, y, z = fields(t if side == 2 else flip(t))
    assert o in ({3}, {0, 3}) and 1 in z <= {0, 1}
    assert x and y and x <= {0, 2} and y <= {0, 1, 2}
    assert 1 not in y or x == {0}
    return x, y, int(0 in o)+int(0 in z), side


def modes(t):
    """Alternatives (row set, combined limit) on the last 86 ordered supports."""
    x, y, e, side = residual(t)
    if 2 in x and 2 in y:
        yield 'silent', frozenset(r for r in t if not r[1]), 2
    if 1 in y:
        cap = e if y == {1} else 0
    elif e == 2:
        cap = 2 if 2 in x else 1
    else:
        cap = 1 if e == 1 and x == {0, 2} else 0
    if cap:
        yield 'side', frozenset(r for r in t if r[0] == side), cap


def reduce_limit(rows, n):
    if len(rows) > n:
        return None
    assert 1 <= n <= 2
    return {r: n+1-len(rows) for r in sorted(rows)}


def subsumes(a, b):
    return all(r in b and b[r] <= n for r, n in a.items())


@lru_cache(maxsize=None)
def boxes(t):
    rule = kind(t)
    if rule == 'zero':
        return ()
    if rule == 'free':
        return ({},)
    if rule == 'singleton':
        return ({bounded_row(t): 1},)
    if rule == 'cap2':
        return (reduce_limit([r for r in t if not r[1]], 2),)
    assert rule == 'open'
    out = []
    for _, rows, n in modes(t):
        b = reduce_limit(rows, n)
        if b is not None and not any(subsumes(a, b) for a in out):
            out = [a for a in out if not subsumes(b, a)]
            out.append(b)
    return tuple(out)


def accepts(counts):
    validate(counts)
    t = frozenset(counts)
    if not t <= set(ALL):
        raise ValueError('Use masks in the range 0 through 3 for two tests.')
    return any(all(counts[r] <= b for r, b in v.items()) for v in boxes(t))


@lru_cache(maxsize=1)
def candidates():
    return tuple((tuple(sorted(t)), v) for t in subsets(ALL) if t for v in boxes(t))


def witness(tests, formula):
    w = table_witness(tests, formula, candidates)
    if w:
        assert accepts(Counter((m, h) for m, h, _ in w['rows']))
    return w


def status(t):
    opts = boxes(t)
    if not opts:
        return 'zero'
    if not opts[0]:
        return 'free'
    return 'limited' if len(opts) == 1 else 'alternative'


def census():
    codes = (RESULTS/'two_test_after_palette.txt').read_text().splitlines()
    for code in codes:
        t = read_code(code)
        bounds = [{str(m)+str(h): n for (m, h), n in v.items()} for v in boxes(t)]
        yield code + ' ' + json.dumps(bounds, sort_keys=True, separators=(',', ':'))


def analytic_test(counts):
    """Direct demand test using the strict rate inequalities in Sections 2 and 3."""
    t = frozenset(counts)
    x, y, e, side = residual(t)
    if 2 in x and 2 in y and sum(c for (_, h), c in counts.items() if h == 0) <= 2:
        return True
    r = sum(c for (m, _), c in counts.items() if m == side)
    # The small-side rate only decreases beyond two.
    for size in range(r, max(r, 3)+1):
        g = 2**size-e
        if 1 in y:
            v = size-sum(c for (m, h), c in counts.items() if m == side and h != 3-side)
            if 4**v > 2*g*g:
                return True
        else:
            a = int(0 in x) + (2**size-1)*int(2 in x)
            if a*a > 2*g*g:
                return True
    return False


def mean_checks():
    """Check the factorization by summing individual row words, including loops."""
    checked = 0
    for x, y, z in product(range(1, 4), repeat=3):
        for c, h in product(range(3), range(z)):
            m = x+y
            s = m+z+c
            n = s+2
            u = (1 << x)-1
            v = ((1 << y)-1) << x
            both = ((1 << z)-1) << m
            total = 1 << (m+z)
            words = Counter(int(bool(bits & (u | both)))+2*bool(bits & (v | both))
                            for bits in range(total))
            D = total-words[3]
            for X, Y in [({0}, {0, 1, 2}), ({0, 2}, {0, 2}), ({2}, {0})]:
                a = sum(words[j] for j in X)
                b = sum(words[j] for j in Y)
                choices = factorial(n)//(factorial(x)*factorial(y)*factorial(z-h)
                                         *factorial(c)*factorial(h)*factorial(n-s))
                direct = Fraction(choices*a**x*b**y*words[1]**(z-h)*words[3]**(n-s), total**n)
                p, w = Fraction(1 << y, D), Fraction(D, total)
                f = c+h
                factored = (comb(n, s)*w**s*(1-w)**(n-s)
                            * comb(s, m+f)*p**(m+f)*(1-p)**(z-h)
                            * comb(m+f, f)*comb(f, c)*comb(m, y)
                            * Fraction(a**x*b**y, (1 << y)**(m+f)))
                assert direct == factored
                checked += 1
    # Large-side completion. Piece counts are expressed in units r/(2*2^j).
    for j in range(3):
        b = 2**j
        for i, k in product(range(b+1), repeat=2):
            assert 5*i != 2*b
            assert (5*i+2*k == 2*b) == (i == 0 and k == b)
            if j <= 1:
                assert 2*(5*i+2*k) != 11*b
    # F(5/2) > 2 + 3/4. Raise both sides to remove all logarithms.
    assert 7**14 > 2**15 * 5**10
    print('Exact factorizations:', checked, 'and completion thresholds passed.')


def formula_checks():
    def conj(items):
        v = items[-1]
        for u in reversed(items[:-1]):
            v = ('and', u, v)
        return v

    def some(v):
        return ('not', ('U', ('not', v)))

    def row(m, h):
        return conj([a if b else ('not', a) for a, b in zip(
            ['p', 'q', ('dia', 'p'), ('dia', 'q')], [m & 1, m & 2, h & 1, h & 2])])

    # This exact support allows either one Y point or two silent points total.
    t = sorted(read_code('03/02/2/1'))
    only = ('U', ('not', conj([('not', row(*r)) for r in t])))
    base = [only]+[some(row(*r)) for r in t]
    for extra_silent, extra_y in product([False, True], repeat=2):
        requirements = base.copy()
        for need, r in [(extra_silent, (0, 0)), (extra_y, (2, 2))]:
            if need:
                for a in ('s', ('not', 's')):
                    requirements.append(some(('and', row(*r), a)))
        failure = witness(['p', 'q'], ('not', conj(requirements)))
        assert bool(failure) == (not (extra_silent and extra_y))
        if failure:
            assert failure['support'] == '03/02/2/1'
    assert witness(['p', 'p'], ('dia', 'p'))
    assert not witness(['p', 'p'], ('or', ('dia', 'p'), ('not', ('dia', 'p'))))
    assert witness(['p', ('dia', 'p')], ('dia', ('dia', 'p')))
    assert not witness(['p', ('dia', 'p')], ('or', ('U', ('not', 'p')), ('dia', ('dia', 'p'))))
    try:
        witness(['p', 'q'], ('dia', 's'))
    except ValueError:
        pass
    else:
        raise AssertionError('A third operand was accepted.')
    print('U, nesting, repeated tests, and the two incomparable bounds passed.')


def audit():
    from local_rules import closure, index, table
    earlier = (RESULTS/'two_test_after_palette.txt').read_text().splitlines()
    todo = {s for code in earlier for t in [read_code(code)] for s in (t, flip(t))}
    counts, values = Counter(), [0]
    for i in range(1, 65536):
        t = table(i)
        assert (kind(t) == 'open') == (t in todo)
        counts[status(t)] += 1
        opts = boxes(t)
        assert all(all(r in t and b in (1, 2) for r, b in opt.items()) for opt in opts)
        for opt in opts:
            other = {next(iter(flip([r]))): b for r, b in opt.items()}
            assert other in boxes(flip(t))
        values.append(int(bool(opts)))
    assert counts == {'zero': 36695, 'free': 28714, 'limited': 120, 'alternative': 6}
    allowed = closure(values)
    earlier_min = (RESULTS/'two_bit_rules.txt').read_text().splitlines()[1:47]
    pos = [index(read_code(code)) for code in earlier_min]
    for i in range(65536):
        assert bool(allowed[i]) == any(j & i == j for j in pos)
    print('All exact supports:', counts, 'Earlier allowed families:', sum(allowed))
    assert list(census()) == (RESULTS/'pair_capacity.txt').read_text().splitlines()
    checked = Counter()
    for t in todo:
        for nums in product((1, 2, 3), repeat=len(t)):
            dem = dict(zip(sorted(t), nums, strict=True))
            ok = accepts(dem)
            assert ok == analytic_test(dem)
            if max(nums) == 1:
                assert capacity(dem) in ('unknown', 'positive' if ok else 'zero')
            checked[ok] += 1
    assert checked == {False: 87048, True: 16146}
    print('Residual demands clipped at three:', checked)
    mean_checks()
    formula_checks()


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    if len(sys.argv) == 1:
        audit()
    elif len(sys.argv) == 3 and sys.argv[1] == '--rows':
        counts = Counter()
        for m, h, n in json.loads(sys.argv[2]):
            if type(n) is not int or n <= 0:
                raise ValueError('Use positive integer demands.')
            counts[m, h] += n
        print('positive' if accepts(counts) else 'zero')
    elif len(sys.argv) == 3 and sys.argv[1] == '--query':
        q = json.loads(sys.argv[2])
        w = witness(q['tests'], q['formula'])
        print(json.dumps({'almost_sure_in_draft': w is None, 'witness': w}))
    else:
        raise ValueError('Supply triples after --rows or a JSON object after --query.')


if __name__ == '__main__':
    main()
