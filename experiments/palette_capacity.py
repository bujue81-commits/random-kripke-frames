"""Capacity certificates from PALETTE_CAPACITY.md, including disjoint tests.

All asymptotic classifications use hand proofs. Demands are lower bounds.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import json
import sys

from colour_capacity import ALL, bounded_row, flip, key, parse, subformulas
from local_rules import one_step
from row_sieve import decision, read_code, validate
from test_assignments_audit import subsets, union

RESULTS = Path(__file__).with_name('results')


def fields(t):
    return tuple(frozenset(h for m, h in t if m == j) for j in range(4))


def new_method(table):
    """Return a rule for an entire support, independently of the demands."""
    for r in (table, flip(table)):
        o, x, y, z = fields(r)
        if not x or not y or o not in ({3}, {0, 3}):
            continue
        if z <= {0} and 3 not in x | y:
            if not (x & y & {1, 2}) or sum(h == 0 for _, h in r) > 2:
                return 'zero', 'silent bound'
            return ('cap2' if any(h == 0 for _, h in r) else 'free'), 'common hit'
        if (2 in x <= {0, 2} and 1 in y <= {0, 1, 2} and 1 in z <= {0, 1}
                and (0 in o or 0 in x or 2 in y)):
            return 'free', 'overlap'
        if o == {0, 3} and x == {0} and y in ({3}, {1, 3}) and z <= {0}:
            return ('free' if z and y == {3} else 'zero'), 'incoming'
    return None


@lru_cache(maxsize=None)
def kind(t):
    prior = one_step(t)
    if prior != 'open':
        return prior
    if key(t) in ('03/1/2/-', '03/2/1/-'):
        return 'zero'
    rule = new_method(t)
    return rule[0] if rule else 'open'


def solve_linear(a, b):
    """Gauss-Jordan elimination on the small cover systems."""
    m = len(b)
    mat = [list(map(Fraction, row+[rhs])) for row, rhs in zip(a, b, strict=True)]
    for j in range(m):
        r = next((i for i in range(j, m) if mat[i][j]), None)
        if r is None:
            return None
        mat[j], mat[r] = mat[r], mat[j]
        mat[j] = [v/mat[j][j] for v in mat[j]]
        for i in range(m):
            if i != j:
                mat[i] = [u-mat[i][j]*v for u, v in zip(mat[i], mat[j], strict=True)]
    return [row[-1] for row in mat]


def fractional_cover(a, masks):
    """Enumerate basic feasible covers. None means some bit is uncovered."""
    masks = sorted(set(masks))
    if union(masks) != a:
        return None
    if a in masks:
        return Fraction(1)
    bits = [1 << j for j in range(a.bit_length()) if a >> j & 1]
    best = None
    for d in range(1, min(len(bits), len(masks))+1):
        for cols in combinations(masks, d):
            if union(cols) != a:
                continue
            rows = [[int(bool(m & bit)) for m in cols] for bit in bits]
            for active in combinations(rows, d):
                sol = solve_linear(active, [1]*d)
                if sol and min(sol) >= 0 and all(
                        sum(x*y for x, y in zip(row, sol)) >= 1 for row in rows):
                    best = sum(sol) if best is None else min(best, sum(sol))
    assert best is not None
    return best


def cover_accepts(tau, t):
    if tau is None or t > 2:
        return False
    a, b = tau.numerator, tau.denominator
    return (a+b)**(a+b) >= (1 << (a*t))*a**a*b**b


def cover_method(counts):
    """The single common nonzero hit theorem, for any finite alphabet."""
    u = union(m for m, _ in counts)
    hits = {h for m, h in counts if m and h}
    if len(hits) != 1 or (0, u) not in counts:
        return None
    a, = hits
    b = u & ~a
    if not b or a & ~u or (b, a) not in counts:
        return None
    if any((not m and h not in (0, u)) or
           (m and m & ~a and m != b and (m, h) != (u, 0)) for m, h in counts):
        return None
    tau = fractional_cover(a, [m for m, h in counts if h == a and m != b])
    t = sum(v for (_, h), v in counts.items() if not h)
    return cover_accepts(tau, t), tau, t


def capacity(counts):
    validate(counts)
    t = frozenset(counts)
    if t <= set(ALL):
        status = kind(t)
        if status == 'cap2':
            return 'positive' if sum(v for (_, h), v in counts.items() if h == 0) <= 2 else 'zero'
        if status == 'singleton':
            return 'positive' if counts[bounded_row(t)] == 1 else 'zero'
        if status != 'open':
            return 'positive' if status == 'free' else 'zero'
    cert = cover_method(counts)
    if cert is not None:
        return 'positive' if cert[0] else 'zero'
    return decision(counts)[0]


def audit():
    codes = (RESULTS/'two_test_after_recovery.txt').read_text().splitlines()
    old = {s for code in codes for t in [read_code(code)] for s in (t, flip(t))}
    assert len(old) == 277
    cases = Counter()
    for s in codes:
        t = read_code(s)
        rule = new_method(t)
        assert rule == new_method(flip(t))
        cases[rule] += 1
    rest = [s for s in codes if kind(read_code(s)) == 'open']
    print('New cases up to exchange:', cases)
    print('Open:', len(rest))
    print('All ordered:', Counter(kind(t) for t in subsets(ALL) if t))
    print('Disjoint:', Counter(kind(t) for t in subsets(ALL[:12]) if t))
    print('Other old:', Counter(kind(t) for t in old))
    overlap = Counter()
    for t in subsets(ALL):
        if not t:
            continue
        a = new_method(t)
        if a is not None and one_step(t) != 'open':
            overlap[one_step(t), a[0]] += 1
    print('Earlier classifications compared:', overlap)
    assert cases == {None: 43, ('cap2', 'common hit'): 37,
                     ('zero', 'silent bound'): 32, ('free', 'overlap'): 27,
                     ('zero', 'incoming'): 3, ('free', 'common hit'): 3,
                     ('free', 'incoming'): 1}
    assert overlap == {('zero', 'zero'): 63, ('free', 'free'): 4}
    assert rest == (RESULTS/'two_test_after_palette.txt').read_text().splitlines()
    assert Counter(kind(t) for t in old) == {'open': 86, 'cap2': 70, 'free': 61, 'zero': 60}
    assert Counter(kind(t) for t in subsets(ALL[:12]) if t) == {
        'zero': 2415, 'free': 1634, 'cap2': 42, 'singleton': 4}
    unit_results = Counter()
    for t in old:
        assert kind(t) == kind(flip(t))
        counts = dict.fromkeys(t, 1)
        unit_results[decision(counts)[0], capacity(counts)] += 1
        if kind(t) != 'open':
            assert capacity(counts) == ('zero' if kind(t) == 'zero' else 'positive')
        if kind(t) == 'cap2':
            silent = [r for r in t if r[1] == 0]
            assert len(silent) in (1, 2)
            for r in silent:
                counts = {row: 1 if row[1] == 0 else 17 for row in t}
                counts[r] = 3-len(silent)
                assert capacity(counts) == 'positive'
                counts[r] += 1
                assert capacity(counts) == 'zero'
    assert unit_results == {('positive', 'positive'): 18, ('unknown', 'zero'): 60,
                            ('unknown', 'positive'): 127, ('unknown', 'unknown'): 72}
    print('Unit demands on the earlier open list:', unit_results)


@lru_cache(maxsize=1)
def disjoint_tables():
    out = []
    for t in subsets(ALL[:12]):
        if not t or kind(t) == 'zero':
            continue
        bounded = {}
        if kind(t) == 'cap2':
            silent = [r for r in t if r[1] == 0]
            bounded = {r: 3-len(silent) for r in silent}
        elif kind(t) == 'singleton':
            bounded = {bounded_row(t): 1}
        else:
            assert kind(t) == 'free'
        out.append((tuple(sorted(t)), bounded))
    return out


def disjoint_witness(tests, formula):
    """Find failure under U(not(p and q)), or return None for validity."""
    return table_witness(tests, formula, disjoint_tables, disjoint=True)


def table_witness(tests, formula, tables, disjoint=False):
    """Try a finite union of boxes of admissible positive row counts."""
    if not isinstance(tests, (list, tuple)) or len(tests) != 2:
        raise ValueError('Supply two test operands.')
    return guarded_witness(tests, formula, tables, key, disjoint)


def guarded_witness(tests, formula, tables, describe, disjoint=False, *, filter_rows=False):
    """The table supplier may optionally use locally consistent rows for pruning."""
    tests = tuple(map(parse, tests))
    a = parse(formula)
    terms = set().union(*(subformulas(t) for t in (*tests, a)))
    atoms = sorted(t for t in terms if isinstance(t, str))
    boxes = sorted((t for t in terms if not isinstance(t, str) and t[0] == 'U'), key=repr)
    cols = {p: 1 << j for j, p in enumerate(tests)}
    hits = [h for h in range(1 << len(tests))
            if all(bool(h & cols[p]) == bool(h >> j & 1) for j, p in enumerate(tests))]
    if any(not isinstance(t, str) and t[0] == 'dia' and t[1] not in cols for t in terms):
        raise ValueError('An unlisted operand occurs under a diamond.')
    for bits in product((False, True), repeat=len(boxes)):
        guess = dict(zip(boxes, bits, strict=True))
        required = {b for b in boxes if not guess[b]} | {None}
        choices = {}
        for vals in product((False, True), repeat=len(atoms)):
            val = dict(zip(atoms, vals, strict=True))
            for h in hits:
                def ev(t):
                    if isinstance(t, str):
                        return val[t]
                    op = t[0]
                    if op == 'dia':
                        return bool(h & cols[t[1]])
                    if op == 'U':
                        return guess[t]
                    if op == 'not':
                        return not ev(t[1])
                    if op == 'and':
                        return ev(t[1]) and ev(t[2])
                    return ev(t[1]) or ev(t[2])
                m = sum(1 << j for j, p in enumerate(tests) if ev(p))
                if disjoint and m == 3:
                    continue
                flags = {b for b in boxes if not ev(b[1])}
                if not flags <= required:
                    continue
                if not ev(a):
                    flags.add(None)
                # Only the set of outstanding witnesses matters within one row.
                choices.setdefault((m, h), {})[frozenset(flags)] = ''.join(str(int(v)) for v in vals)
        candidates = tables(choices.keys()) if filter_rows else tables()
        for t, bounds in candidates:
            if any(r not in choices for r in t):
                continue
            opts = [list(combinations(choices[r], min(len(choices[r]), b)))
                    for r, b in bounds.items()]
            for selected in product(*opts):
                limited = dict(zip(bounds, selected, strict=True))
                missing = required.copy()
                rows = []
                for r in t:
                    for j, flags in enumerate(limited.get(r, choices[r])):
                        if j == 0 or flags & missing:
                            rows.append([*r, choices[r][flags]])
                            missing -= flags
                if not missing:
                    if disjoint:
                        assert capacity(Counter((m, h) for m, h, _ in rows)) == 'positive'
                    return {'support': describe(t), 'atoms': atoms, 'rows': rows}
    return None


def finite_checks():
    # Scalar first moment for m missed rows, including the mass of a silent
    # row conditional on missing at least one of two disjoint sets.
    checked = 0
    for x in range(1, 5):
        for y in range(1, 5):
            for z, c in product(range(3), repeat=2):
                a, b = (1 << x)-1, ((1 << y)-1) << x
                shared = ((1 << z)-1) << (x+y)
                rows = range(1 << (x+y+z+c))
                counts = Counter(bool(w & (a | shared))+2*bool(w & (b | shared)) for w in rows)
                assert counts[0] == 1 << c
                assert counts[1] == ((1 << x)-1) << c
                assert counts[2] == ((1 << y)-1) << c
                assert (len(rows)-counts[3]) == (2**x+2**y-1)*counts[0]
                checked += 1
    print('Silent conditional row counts:', checked)
    for d in range(2, 9):
        a = (1 << d)-1
        private = [1 << i for i in range(d)]
        assert fractional_cover(a, private) == d
        # All complements of one singleton. Uniform weights solve the LP.
        tau = fractional_cover(a, [a ^ i for i in private])
        assert tau == Fraction(d, d-1)
        assert cover_accepts(tau, 1) and not cover_accepts(tau, 2)
        counts = {(0, 2*a+1): 1, (a+1, a): 1, (0, 0): 1}
        counts.update({(i, a): 3 for i in private})
        assert capacity(counts) == ('positive' if d <= 3 else 'zero')
    assert cover_accepts(Fraction(1), 2)
    assert not cover_accepts(Fraction(1), 3)
    assert fractional_cover(7, [3, 1]) is None
    print('Fractional covers through eight private attributes passed.')


def formula_checks():
    def both(*args):
        out = args[-1]
        for a in reversed(args[:-1]):
            out = ('and', a, out)
        return out

    def some(a):
        return ('not', ('U', ('not', a)))

    # Exact support 03/1/1/-. A third distinct colour on the only silent
    # row changes satisfiability under the disjointness guard.
    hp, hq = ('dia', 'p'), ('dia', 'q')
    silent = both(('not', 'p'), ('not', 'q'), ('not', hp), ('not', hq))
    visible = both(('not', 'p'), ('not', 'q'), hp, hq)
    x = both('p', hp, ('not', hq))
    y = both('q', hp, ('not', hq))
    allowed = ('U', ('or', ('or', silent, visible), ('or', x, y)))
    table = both(allowed, some(x), some(y), some(visible))
    colours = [some(both(silent, s, t)) for s, t in
               [('r', 's'), ('r', ('not', 's')), (('not', 'r'), 's')]]
    for demand in (1, 2, 3):
        a = ('not', both(table, *colours[:demand]))
        w = disjoint_witness(['p', 'q'], a)
        if demand <= 2:
            assert w and w['support'] == '03/1/1/-'
        else:
            assert w is None
    assert disjoint_witness(['p', 'q'], ('not', ('and', 'p', 'q'))) is None
    assert disjoint_witness(['p', ('not', 'p')], ('and', hp, ('dia', ('not', 'p'))))
    assert disjoint_witness(['p', 'p'], hp)
    print('Disjoint formula tests passed, including two versus three silent colours.')


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    if len(sys.argv) == 1:
        audit()
        finite_checks()
        formula_checks()
    elif len(sys.argv) == 3 and sys.argv[1] == '--query':
        q = json.loads(sys.argv[2])
        w = disjoint_witness(q['tests'], q['formula'])
        print(json.dumps({'valid_under_disjoint_guard_in_draft': w is None, 'witness': w}))
    elif len(sys.argv) == 3 and sys.argv[1] == '--rows':
        counts = Counter()
        for m, h, n in json.loads(sys.argv[2]):
            if type(n) is not int or n <= 0:
                raise ValueError('Use positive integer demands.')
            counts[m, h] += n
        print(capacity(counts))
    else:
        raise ValueError('Supply a JSON object after --query or triples after --rows.')


if __name__ == '__main__':
    main()
