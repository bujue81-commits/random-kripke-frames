"""Finite checks and explicit frames for PHASE_SEPARATION.md.

All formulas use the repository prefix syntax. A frame is a list of integer
row masks with bit j set precisely for an edge to j. Valuations use the same
bit order on vertices. Asymptotic statements are proved separately on paper.
"""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, perm
from pathlib import Path
import json
import sys

RESULTS = Path(__file__).with_name('results')/'phase_separation.json'


def parameters(a):
    if type(a) is not int or a <= 0 or a % 2 == 0:
        raise ValueError('The phase index must be a positive odd integer.')
    r = a.bit_length()
    return r, (1 << r)-a


def fold(op, items):
    first, *rest = items
    for x in rest:
        first = (op, first, x)
    return first


def letters(a):
    r, _ = parameters(a)
    return tuple(f'p{a}_{j}' for j in range((r+1).bit_length()))


def formula(a, basic=True):
    """Truth requires a nonempty core, distinct marks and the three row rules."""
    r, b = parameters(a)
    atoms = letters(a)

    def colour(i):
        return fold('and', [p if i >> j & 1 else ('not', p) for j, p in enumerate(atoms)])

    def all_points(f):
        return ('not', ('dia', ('dia', ('not', f)))) if basic else ('U', f)

    def some(f):
        return ('not', all_points(('not', f)))

    def implies(f, g):
        return ('or', ('not', f), g)

    core = colour(1)
    marks = [colour(i+2) for i in range(r)]
    special = fold('or', marks)
    hits = [('dia', m) for m in marks]

    def below(limit):
        # At the most significant differing bit the word has zero, limit one.
        clauses = []
        for i in range(r):
            if limit >> i & 1:
                upper = [hits[j] if limit >> j & 1 else ('not', hits[j])
                         for j in range(i+1, r)]
                clauses.append(fold('and', [('not', hits[i]), *upper]))
        return fold('or', clauses)

    misses = ('not', ('dia', core))
    rules = [implies(core, ('and', misses, below(a))),
             implies(special, ('not', ('dia', ('or', core, special)))),
             implies(('and', ('not', core), misses), below(b))]
    return fold('and', [some(core), *map(some, marks), all_points(fold('and', rules))])


def target_size(a):
    r, b = parameters(a)
    return r+a+b+(1 << r)*sum(comb(a+b, i) for i in range(a))


def target(a):
    """Build the target explicitly. No size cap is needed for target_size."""
    r, b = parameters(a)
    if target_size(a) > 10000:
        raise ValueError('Use --size for this large target.')
    # Order the groups P, E, then the r individual marks, then the bulk lists.
    groups = a+b
    bulk = groups+r
    lists = [(m, missed) for m in range(1 << r) for j in range(a)
             for missed in combinations(range(groups), j)]
    n = bulk+len(lists)
    assert n == target_size(a)
    all_bulk = ((1 << n)-1) ^ ((1 << bulk)-1)
    groups_mask = (1 << groups)-1
    background = all_bulk | (groups_mask ^ ((1 << a)-1))
    rows = [background | (m << groups) for m in (*range(a), *range(b))]
    rows += [background]*r
    rows += [all_bulk | (m << groups) | (groups_mask ^ sum(1 << j for j in missed))
             for m, missed in lists]
    colours = [1]*a+[0]*b+list(range(2, r+2))+[0]*len(lists)
    names = ([f'P{m}' for m in range(a)]+[f'E{m}' for m in range(b)]
             +[f'Q{i}' for i in range(r)])
    names += [f'V{m} miss '+','.join(names[j] for j in missed) for m, missed in lists]
    return rows, colours, names


def valuation(a, colours):
    return {p: sum(1 << i for i, c in enumerate(colours) if c >> j & 1)
            for j, p in enumerate(letters(a))}


def evaluate(f, rows, val):
    all_points = (1 << len(rows))-1

    @cache
    def ev(g):
        if isinstance(g, str):
            return val[g]
        op = g[0]
        x = ev(g[1])
        if op == 'and':
            return x & ev(g[2])
        if op == 'or':
            return x | ev(g[2])
        if op == 'not':
            return all_points ^ x
        if op == 'U':
            return all_points if x == all_points else 0
        assert op == 'dia'
        return sum(1 << i for i, row in enumerate(rows) if row & x)
    return ev(f)


def inspect(f):
    if isinstance(f, str):
        return {f}, 0, False
    data = [inspect(t) for t in f[1:]]
    return (set.union(*(d[0] for d in data)), max(d[1] for d in data)+int(f[0] == 'dia'),
            f[0] == 'U' or any(d[2] for d in data))


def pack_target(a):
    rows, colours, labels = target(a)
    return {'index': a, 'vertex_names': labels, 'edges': [[j for j in range(len(rows))
             if h >> j & 1] for h in rows], 'true_at': {p: [i for i in range(len(rows))
             if mask >> i & 1] for p, mask in valuation(a, colours).items()}}


def two_steps(rows):
    n = len(rows)
    return all(any(h >> k & 1 and rows[k] >> j & 1 for k in range(n))
               for h in rows for j in range(n))


def search_target(rows, a):
    """Exhaust all mark choices and cores, using only the given relation."""
    r, b = parameters(a)
    # Loop-bearing vertices cannot be in the core or in any mark colour.
    pool = [i for i, h in enumerate(rows) if not h >> i & 1]
    for marks in permutations(pool, r):
        mark_mask = sum(1 << i for i in marks)
        blocked = mark_mask
        for i in marks:
            blocked |= rows[i]
        if any(rows[i] & mark_mask for i in marks):
            continue

        def word(h):
            return sum(((h >> j) & 1) << t for t, j in enumerate(marks))

        available = sum(1 << i for i in pool
                        if not blocked >> i & 1 and word(rows[i]) < a)
        if not available:
            continue
        # Every point whose mark word is too large for an exterior miss
        # either lies in the core or must hit a core point.
        required = []
        for i, h in enumerate(rows):
            choices = (h | (1 << i)) & available
            if choices != available and word(h) >= b:
                required.append(choices)
                if not choices:
                    break
        if 0 in required:
            continue
        core = available
        while core:
            if all(core & u for u in required) and all(
                    not rows[i] & core for i in pool if core >> i & 1):
                colours = [(core >> i) & 1 for i in range(len(rows))]
                for j, v in enumerate(marks):
                    colours[v] = j+2
                assert evaluate(formula(a, False), rows, valuation(a, colours))
                return True
            core = (core-1) & available
    return False


def target_checks():
    for a in (1, 3, 5, 7):
        rows, colours, _ = target(a)
        n = target_size(a)
        assert [d for d in (1, 3, 5, 7) if search_target(rows, d)] == [a]
        # Having an all-one row with an all-one column suffices for two steps.
        assert any(h == (1 << n)-1 and all(t >> j & 1 for t in rows)
                   for j, h in enumerate(rows))
        for basic in (True, False):
            f = formula(a, basic)
            assert inspect(f) == (set(letters(a)), 3 if basic else 1, not basic)
            assert evaluate(f, rows, valuation(a, colours)) == (1 << n)-1
    assert (target_size(1), target_size(3)) == (5, 50)
    assert len(letters(1)) == len(letters(3)) == 2
    assert set(letters(1)).isdisjoint(letters(3))
    print('All 16 target/formula searches, two-step reachability, depth and disjoint letters passed.')


def stabilizer(a):
    """Number of permutations of mark positions preserving the initial segment."""
    r, _ = parameters(a)
    return sum(all(sum(1 << p[j] for j in range(r) if m >> j & 1) < a
                   for m in range(a)) for p in permutations(range(r)))


def indicators(n, s, a):
    """Enumerate distinct events by allowed words, without using the stabilizer."""
    r, _ = parameters(a)
    full = (1 << n)-1
    seen = set()
    for points in combinations(range(n), s):
        mask = sum(1 << i for i in points)
        for marks in permutations(points, r):
            bitset = sum(1 << i for i in marks)
            def word(m):
                return sum(1 << v for j, v in enumerate(marks) if m >> j & 1)
            low = frozenset(map(word, range(a)))
            forbidden = frozenset(bitset ^ x for x in low)
            key = (mask, bitset, low)
            if key in seen:
                continue
            seen.add(key)
            core = mask ^ bitset
            allowed = []
            for i in range(n):
                if core >> i & 1:
                    ok = lambda x: x & mask in low
                elif bitset >> i & 1:
                    ok = lambda x: not x & mask
                else:
                    ok = lambda x: x & mask not in forbidden
                allowed.append(frozenset(x for x in range(full+1) if ok(x)))
            yield tuple(allowed)


def matches(rows, events):
    return sum(all(x in allowed for x, allowed in zip(rows, e)) for e in events)


def factor_checks(n=4):
    result = {}
    for a in (1, 3):
        r, _ = parameters(a)
        for s in range(r+1, n+1):
            events = list(indicators(n, s, a))
            count = comb(n, s)*perm(s, r)//stabilizer(a)
            assert count == len(events)
            hist = Counter(matches(rows, events) for rows in product(range(1 << n), repeat=n))
            mean_num = count*a**(s-r)*((1 << s)-a)**(n-s)*(1 << (n*(n-s)))
            assert sum(k*v for k, v in hist.items()) == mean_num
            pair_num = 0
            for t, u in product(events, repeat=2):
                size = 1
                for x, y in zip(t, u):
                    size *= len(x & y)
                pair_num += size
            assert sum(k*k*v for k, v in hist.items()) == pair_num
            result[f'{a}/{s}'] = [count, mean_num, pair_num, (1 << (n*n))-hist[0]]
    return result



def syntax_checks():
    # Try every two-letter valuation on all three-point frames. Compare the
    # full modal search with selection of a single point of each mark colour.
    n = 3
    pairs = 0
    for a in (1, 3):
        r, _ = parameters(a)
        events = [event for s in range(r+1, n+1) for event in indicators(n, s, a)]
        basic, global_f = formula(a), formula(a, False)
        vals = [valuation(a, cs) for cs in product(range(4), repeat=n)]
        for rows in product(range(1 << n), repeat=n):
            actual = False
            check_local = two_steps(rows)
            for v in vals:
                result = evaluate(global_f, rows, v)
                actual |= bool(result)
                if check_local:
                    assert result == evaluate(basic, rows, v)
                pairs += 1
            assert actual == bool(matches(rows, events))
    print('Formula and event equivalence checked on', pairs, 'labelled cases.')


def gap_checks():
    # Allow different mark sets and orderings while the core stays fixed.
    # The easier case of changed cores is controlled by monotonicity.
    total = 0
    for a in range(1, 16, 2):
        r, b = parameters(a)
        assert a+b == 1 << r
        base = tuple(range(r))
        def forbidden(marks):
            return {x for x in range(1 << (2*r))
                    if sum(((x >> v) & 1) << i for i, v in enumerate(marks)) >= b}
        f = forbidden(base)
        assert len(f) == a*(1 << r)
        assert all(2*sum((x >> i) & 1 for x in f) >= len(f) for i in base)
        same = 0
        for marks in permutations(range(2*r), r):
            g = forbidden(marks)
            if f == g:
                same += 1
                assert set(marks) == set(base)
            else:
                assert len(f & g) <= a*(1 << r)-1
            total += 1
        assert same == stabilizer(a)
    print('Exterior overlap gap checked on', total, 'ordered pairs up to relabelling.')


def report():
    return {'targets': {str(i): target_size(i) for i in range(1, 16, 2)},
            'four_points': factor_checks()}


def audit():
    data = report()
    assert data == json.loads(RESULTS.read_text('utf-8'))
    print('Exact first/second moments and event counts on all 65,536 four-point frames passed.')
    gap_checks()
    target_checks()
    syntax_checks()


def main(args):
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    if not args:
        audit()
    elif len(args) == 2 and args[0] in ('--basic', '--global', '--target', '--size'):
        a = int(args[1])
        if args[0] == '--size':
            print(target_size(a))
        elif args[0] == '--target':
            print(json.dumps(pack_target(a)))
        else:
            print(json.dumps(formula(a, args[0] == '--basic')))
    else:
        raise ValueError('Specify --basic, --global, --size or --target and a positive odd index.')


if __name__ == '__main__':
    main(sys.argv[1:])
