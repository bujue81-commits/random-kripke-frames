"""Arbitrary letter counts on comparable test sets, and a wider sieve.

The probability results used here are hand arguments in COLOUR_CAPACITY.md.
Run without arguments to reproduce the finite checks. The --query mode takes
a JSON object with tests [p,q] and formula a. It checks validity of
U(p -> q) -> a. "either" accepts comparison in either direction.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import comb
from fractions import Fraction
import json
import sys

from test_assignments_audit import classify, key, subsets
from two_test_decision import exclusions

ALL = tuple(product(range(4), repeat=2))
SWAP = (0, 2, 1, 3)
ZERO = {'unrealizable', 'extension', 'kernel', 'miss', 'cross',
        'two marks', 'independent layers', 'earlier multinomial', 'symmetric exterior'}
FREE = {'profile', 'strict', 'silent', 'mixed', 'exterior', 'growing', 'logarithmic'}


def flip(table):
    return frozenset((SWAP[m], SWAP[h]) for m, h in table)


def comparable(table):
    return not {1, 2} <= {m for m, _ in table}


def separated(table):
    return (0, 1) in table or (0, 2) in table


def orient(table):
    """Put the smaller set first, or let the exterior hit the first alone."""
    if comparable(table):
        return flip(table) if any(m == 1 for m, _ in table) else table
    return flip(table) if (0, 2) in table else table


@lru_cache(maxsize=None)
def method(table):
    previous = classify(table)
    if previous != 'remaining':
        return previous
    if not comparable(table) and not separated(table):
        if exclusions(table) or exclusions(flip(table)):
            return 'earlier multinomial'
        for r in (table, flip(table)):
            if (all(h == 0 for m, h in r if m & 1)
                    and any(m == 2 and not h & 1 for m, h in r)):
                return 'symmetric exterior'
        return 'open'
    r = orient(table)
    o, x, y, z = ({h for m, h in r if m == i} for i in range(4))
    assert y and (x or z) and x | z <= {0, 2}
    assert o in ({0, 1, 3}, {1, 3}) if x else o in ({0, 3}, {3})
    assert not (1 in y and not x)
    assert 0 in o or y & {0, 2}  # at least one unmarked outside miss of P
    if x | z == {0}:
        assert 0 in o
        if y & {0, 2}:
            return 'two marks' if len(y) > 1 else 'singleton'
        return 'silent'
    if x | z == {0, 2}:
        return 'mixed'
    if y & {1, 3}:
        return 'exterior'
    if 2 in y:
        return 'growing'
    assert y == {0}
    return 'logarithmic' if 0 in o else 'independent layers'


def bounded_row(table):
    """Only this row, when present, has an upper bound on its multiplicity."""
    if method(table) == 'singleton':
        v = orient(table)
        r = next((m, h) for m, h in v if m == 2)
        return r if v == table else (SWAP[r[0]], SWAP[r[1]])
    return None


def verdict(table):
    m = method(table)
    if m in ZERO:
        return 'zero'
    if m in FREE:
        return 'free'
    assert m in {'open', 'singleton'}
    return m


def sufficient(counts):
    """Demand exact support and at least these many points on each row."""
    if not counts or not counts.keys() <= set(ALL) or any(
            type(t) is not int or t < 1 for t in counts.values()):
        raise ValueError("Supply a nonempty support with positive integer demands.")
    r = frozenset(counts)
    result = verdict(r)
    if result == 'open':
        return None
    if result == 'zero':
        return False
    limited = bounded_row(r)
    return limited is None or counts[limited] == 1


def audit_tables():
    tables = [r for r in subsets(ALL) if r]
    for r in tables:
        assert verdict(r) == verdict(flip(r))
        if verdict(r) == 'open':
            assert not comparable(r) and not separated(r)
            assert (0, 3) in r
        if verdict(r) == 'singleton':
            assert sufficient(dict.fromkeys(r, 1))
            demand = dict.fromkeys(r, 4)
            demand[bounded_row(r)] = 1
            assert sufficient(demand)
            demand[bounded_row(r)] = 2
            assert not sufficient(demand)
    for title, check in [('all', lambda r: True), ('comparable', comparable),
                         ('outside hit', separated),
                         ('union of the last two', lambda r: comparable(r) or separated(r))]:
        group = [r for r in tables if check(r)]
        print(title, len(group), sorted(Counter(map(verdict, group)).items()))
    canonical = {min(key(r), key(flip(r))) for r in tables if verdict(r) == 'open'}
    extra = {min(key(r), key(flip(r))): method(r) for r in tables
             if method(r) in (ZERO | FREE | {'singleton'}) -
             {'profile', 'strict', 'unrealizable', 'extension', 'kernel', 'miss', 'cross',
              'earlier multinomial', 'symmetric exterior'}}
    print("New cases modulo interchange:", sorted(Counter(extra.values()).items()))
    print("Unresolved modulo interchange:", len(canonical))
    assert Counter(map(verdict, tables)) == dict(free=27955, open=981, singleton=12, zero=36587)
    nested = Counter(verdict(r) for r in tables if comparable(r))
    assert nested == dict(free=399, singleton=4, zero=7532)
    assert len(canonical) == 514
    from pathlib import Path
    path = Path(__file__).with_name('results') / 'two_test_residual.txt'
    assert path.read_text(encoding='utf-8').splitlines() == sorted(canonical)
    # Every known one-letter answer must agree at unit demand.
    from two_test_decision import classify_all, POSITIVE
    earlier, _, _ = classify_all()
    checked = 0
    for r, old in earlier.items():
        answer = sufficient(dict.fromkeys(r, 1))
        if answer is not None:
            assert answer == (old in POSITIVE), key(r)
            checked += 1
    print(f"Agreement with the earlier one-letter list: {checked} overlaps.")
    assert Counter(extra.values()) == {'singleton': 6, 'two marks': 24, 'silent': 7,
                                      'mixed': 229, 'exterior': 48, 'growing': 11,
                                      'logarithmic': 3, 'independent layers': 3}


def parse(formula):
    if isinstance(formula, str) and formula:
        return formula
    if (not isinstance(formula, (tuple, list)) or not formula or
            not isinstance(formula[0], str) or
            len(formula) != {'not': 2, 'and': 3, 'or': 3, 'U': 2, 'dia': 2}.get(formula[0])):
        raise ValueError("Use nonempty string atoms and not, and, or, U, dia arrays.")
    return (formula[0], *map(parse, formula[1:]))


def subformulas(a):
    if isinstance(a, str):
        return {a}
    return {a}.union(*(subformulas(arg) for arg in a[1:]))


def region(table, guard):
    if guard == 'include':
        return not any(m == 1 for m, _ in table)
    if guard == 'either':
        return comparable(table)
    if guard == 'covered':
        return comparable(table) or separated(table)
    raise ValueError("Guard must be include, either, or covered.")


@lru_cache(maxsize=3)
def available(guard):
    rows = tuple(r for r in ALL if guard != 'include' or r[0] != 1)
    candidates = []
    for r in subsets(rows):
        if not r or not region(r, guard):
            continue
        status = verdict(r)
        assert status != 'open'
        if status != 'zero':
            candidates.append((tuple(sorted(r)), bounded_row(r)))
    return candidates


def witness(tests, formula, guard='include'):
    """Return a coloured table for guarded failure or None for validity.

    Guess the truth bits of universal subformulas. For each such guess
    include all locally consistent letter vectors, choosing only one on
    a row of capacity one. Then check the missing global witnesses.
    """
    if not isinstance(tests, (list, tuple)) or len(tests) != 2:
        raise ValueError("Give exactly two test operands, repeating one if needed.")
    p, q = map(parse, tests)
    a = parse(formula)
    parts = set().union(*(subformulas(t) for t in (a, p, q)))
    atoms = sorted(t for t in parts if isinstance(t, str))
    boxes = sorted([t for t in parts if not isinstance(t, str) and t[0] == 'U'], key=repr)
    cols = {p: 1, q: 2}
    if any(not isinstance(t, str) and t[0] == 'dia' and t[1] not in cols for t in parts):
        raise ValueError("Each local diamond must have one of the two listed operands.")
    for guess in product((False, True), repeat=len(boxes)):
        glob = dict(zip(boxes, guess, strict=True))
        choices = {r: [] for r in ALL}
        needed = {i for i, b in enumerate(guess) if not b} | {-1}
        for values in product((False, True), repeat=len(atoms)):
            valuation = dict(zip(atoms, values, strict=True))
            for h in range(4):
                def evaluate(t):
                    if isinstance(t, str):
                        return valuation[t]
                    if t[0] == 'U':
                        return glob[t]
                    if t[0] == 'dia':
                        return bool(h & cols[t[1]])
                    if t[0] == 'not':
                        return not evaluate(t[1])
                    if t[0] == 'and':
                        return evaluate(t[1]) and evaluate(t[2])
                    return evaluate(t[1]) or evaluate(t[2])

                m = int(evaluate(p)) + 2*int(evaluate(q))
                if p == q and h in (1, 2):
                    continue
                fails = {i for i, t in enumerate(boxes) if not evaluate(t[1])}
                if any(guess[i] for i in fails):
                    continue
                if not evaluate(a):
                    fails.add(-1)
                choices[m, h].append((values, fails))
        for table, limit in available(guard):
            if not all(choices[r] for r in table):
                continue
            for unique in choices[limit] if limit is not None else [None]:
                covered = set()
                selected = []
                for row in table:
                    for j, (v, flags) in enumerate([unique] if row == limit else choices[row]):
                        if not j or flags - covered:
                            selected.append([*row, ''.join(str(int(x)) for x in v)])
                            covered.update(flags)
                if covered >= needed:
                    return {'support': key(table), 'atoms': atoms, 'rows': selected}
    return None


def examples():
    # Requiring two colours on the same exceptional row changes the answer.
    def exists(t):
        return ('not', ('U', ('not', t)))
    y = ('and', 'q', ('not', 'p'))
    independent = ('U', ('or', ('not', 'q'), ('not', ('dia', 'q'))))
    hit = ('U', ('or', ('not', ('dia', 'q')), ('dia', 'p')))
    partial = ('and', independent, hit)
    divided = ('and', exists(('and', y, 'r')), exists(('and', y, ('not', 'r'))))
    one = ('not', ('and', partial, exists(y)))
    two = ('not', ('and', partial, divided))
    few = witness(['p', 'q'], one)
    assert few and few['support'] == '03/-/0/0'
    assert witness(['p', 'q'], two) is None
    assert witness(['p', 'q'], ('not', divided)) is not None
    assert witness(['p', 'q'], ('or', ('not', ('dia', 'p')), ('dia', 'q'))) is None
    assert witness(['p', 'q'], ('or', ('not', ('dia', 'p')), ('dia', 'q')), 'either')
    # A global test and an operand that uses the other local test.
    q = ('or', 'p', ('dia', 'p'))
    assert witness(['p', q], ('or', ('not', ('U', 'p')), ('U', ('dia', q)))) is None
    assert witness(['p', 'p'], ('not', ('and', ('dia', 'p'), ('not', ('dia', 'p'))))) is None
    # A genuinely noncomparable pair separated from outside.
    x = ('and', 'p', ('not', 'q'))
    outside = ('not', ('or', 'p', 'q'))
    sep = ('and', outside, ('and', ('dia', 'p'), ('not', ('dia', 'q'))))
    fails = ('not', ('and', exists(x), ('and', exists(y), exists(sep))))
    assert witness(['p', 'q'], fails, 'either') is None
    assert witness(['p', 'q'], fails, 'covered') is not None
    try:
        witness(['p', 'q'], ('dia', 'r'))
    except ValueError:
        pass
    else:
        raise AssertionError("A third operand must not be accepted.")
    print("Guard tests, including one versus two required colours, passed.")


def finite_layers():
    # Count elementary events on all directed matrices through order four.
    checked = 0
    for n in range(2, 5):
        counts = Counter()
        for rows in product(range(1 << n), repeat=n):
            for s in range(1, 1 << n):
                if any(r & s for i, r in enumerate(rows) if s >> i & 1):
                    continue
                f = [i for i, r in enumerate(rows) if not s >> i & 1 and not r & s]
                t, k = len(f), s.bit_count()
                if not t:
                    continue
                counts[k, t, 0] += 1
                eligible = sum(all(not rows[i] >> j & 1 for i in f) for j in f)
                for b in range(1, eligible+1):
                    counts[k, t, b] += comb(eligible, b)
        for k in range(1, n):
            q = Fraction(1, 2**k)
            for t in range(1, n+1-k):
                base = comb(n, k)*q**k*comb(n-k, t)*q**t*(1-q)**(n-k-t)
                for b in range(t+1):
                    predicted = base*comb(t, b)*Fraction(1, 2**(b*t))
                    assert predicted == Fraction(counts[k, t, b], 2**(n*n))
                    checked += 1
    print(f"All directed frames through order four: {checked} layer means.")


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    if len(sys.argv) > 1:
        if len(sys.argv) != 3 or sys.argv[1] != '--query':
            raise ValueError("Use --query followed by a JSON object.")
        data = json.loads(sys.argv[2])
        result = witness(**data)
        print(json.dumps({'guarded_almost_sure': result is None, 'failure': result}))
        return
    audit_tables()
    finite_layers()
    examples()


if __name__ == '__main__':
    main()
