"""Decision procedure for one letter and at most two local diamond operands.

The classification uses hand estimates in paper/TWO_TEST_COMPLETION.md.
Run without arguments for the finite checks, or give a JSON formula.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import json
import sys

from test_assignments_audit import (EXAMPLES, classify, compatible, key, strict_certificate,
                                    subsets, template, union)


def support(edges, memberships):
    return frozenset((m, union(memberships[j] for j in row))
                     for m, row in zip(memberships, edges, strict=True))


def profile_target(table):
    """Keep outgoing masks on old points. Merge unreserved copies."""
    types = sorted(table)
    n = len(types)
    ell = min(compatible(table, 3))
    common = 3
    for _, h in types:
        common &= h
    edges = [{i for i, (q, _) in enumerate(types) if not q & ~h} for _, h in types]
    labels = [m for m, _ in types]
    for out in subsets(range(n)):
        hit = union(labels[j] for j in out) | ell
        labels.append(next(m for m, h in types if h == hit and not m & ~(common & ell)))
        edges.append(set(out))
    defaults = range(n, len(edges))
    for i, (m, h) in enumerate(types):
        if not m & ~ell and not ell & ~h:
            edges.append({i} | {j for j in edges[i] if labels[j] & ~ell})
            labels.append(m)
    for i, row in enumerate(edges):
        row.update(defaults if i < n else range(n, len(edges)))
    return edges, labels


def strict_target(table):
    """One small positive perturbation, checked by exact integer arithmetic."""
    types = sorted(table)
    seed = {(m, h): w for m, h, w in strict_certificate(table)}
    n = len(types)
    scale = 10**6
    weight = [seed.get(t, 0)*(scale//10)+1 for t in types]
    edges = [{i for i, (q, _) in enumerate(types) if not q & ~h} for _, h in types]
    labels = [m for m, _ in types]
    for missing in subsets(range(n)):
        w = sum(weight[i] for i in missing)
        assert w != scale
        if missing:
            assert sum(weight[i]*weight[j] for i in missing for j in missing - edges[i]) < scale*w
        if w < scale:
            seen = set(range(n)) - missing
            assert (0, union(labels[j] for j in seen)) in table
            edges.append(seen)
            labels.append(0)
    for row in edges:
        row.update(range(n, len(edges)))
    return edges, labels


def save_frame(catalogue, frame):
    edges, labels = frame
    code = key(support(edges, labels))
    common = set.intersection(*edges)
    assert len(edges) <= 748 and any(len(edges[i]) == len(edges) for i in common)
    assert code not in catalogue
    catalogue[code] = {'membership': labels,
                       'successors_hex': [format(sum(1 << i for i in row), 'x') for row in edges]}
    return support(edges, labels)


def small_layer(t, joined):
    # E is split by exact hits on the t singletons in F. The last singleton
    # has a loop for t = 2. All nonempty choices of E-pieces occur outside.
    m = (3 if joined else 1)
    labels = [m]*(1 << t) + [2]*t
    base = len(labels)
    edges = [{(1 << t)+i for i in range(t) if h >> i & 1} for h in range(1 << t)]
    edges += [set()] if t == 1 else [set(), {base-1}]
    for h in range(1 << base):
        if h & ((1 << (1 << t))-1):
            edges.append({i for i in range(base) if h >> i & 1})
            labels.append(0)
    for row in edges:
        row.update(range(base, len(edges)))
    return edges, labels


def marked(n, joined):
    # markedTarget in RandomKripke/MarkedKernel.lean
    ext = set(range(4, n))
    edges = [set(), {2, 3}, {2, 3}, {0, 2, 3}]
    for i in range(4, n):
        miss = (i-4)//2
        edges.append({1} | ({0} if i % 2 else set()) |
                     {2+j for j in range(2) if not (miss >> j & 1)})
    return [row | ext for row in edges], [2, 3 if joined else 1, 2, 2]+[0]*(n-4)


# Coordinates are E,F,U in that order. The last two entries denote the
# leading weights of the pieces before splitting, and the critical weight.
REGIMES = {
    'D': ((1, 2, 1), (1, 1, 0), 1),
    'B': ((1, 2, 3), (1, 1, 2), 3),
    'C': ((3, 2, 1), (1, 1, 1), 2),
}


def active_target(regime, e, f, has_u=True):
    """Construct one quotient by the exact two-stage signature rule.

    We choose distinct square-root deviations 1, 2, 4 for the splits
    and 16 upwards for every additional class of linear size.
    """
    labels, weights, level = REGIMES[regime]
    # Entries are (group, leading size in units k/2, sqrt deviation, tag).
    active = []
    for g, w in enumerate(weights):
        if g == 2 and not has_u:
            continue
        if (g == 0 and e) or (g == 1 and f) or not w:
            active.append((g, 0, 0, 'mark'))
        if not w:
            continue
        split = f if g < 2 else (regime == 'B' and e)
        if split:
            active.extend([(g, w, 1 << g, 'yes'), (g, w, -(1 << g), 'no')])
        else:
            active.append((g, 2*w, 0, 'whole'))
    vals = [labels[g] for g, *_ in active]
    edges = []
    for g, _, _, tag in active:
        want = 0 if g < 2 and tag == 'mark' else (2 if g < 2 else 1)
        edges.append({i for i, (h, _, _, dest) in enumerate(active)
                      if labels[h] == want and
                      (dest != 'mark' or tag != 'no')})
    n = len(active)
    light, bulk = [], []
    for mask in range(1 << n):
        row = {i for i in range(n) if mask >> i & 1}
        if union(vals[i] for i in row) != 3:
            continue
        miss = [a for i, a in enumerate(active) if i not in row]
        weight = sum(a[1] for a in miss)
        drift = sum(a[2] for a in miss)
        if (weight, drift) < (2*level, 0):
            bulk.append((row, weight, drift))
        elif (weight, drift) == (2*level, 0):
            assert all(sum(int(i == g and w > 0) for i, w, _, _ in miss)
                       in (0, sum(int(i == g and w > 0) for i, w, _, _ in active))
                       for g in range(3))
            if regime == 'D' and any(i == 1 and w for i, w, _, _ in miss):
                continue  # bounded-mean signatures are suppressed
            # Expected count in k units from n*2^(-missed sizes) times
            # the probability of the prescribed bits on all singletons.
            groups = {g for g, w, _, _ in miss if w}
            offset = sum(1 for g, w, _, _ in active if not w and g < 2 and g in groups)
            offset += int(regime == 'D' and has_u) + int(regime == 'C' and 2 in groups)
            singles = sum(not w for _, w, _, _ in active)
            power = int(regime != 'C') + offset - singles
            assert power >= -1
            light.append((row, 1 << (1+power)))
    edges.extend(row for row, _ in light)
    for row in edges:
        row.update(range(n, n+len(light)))
    start = len(edges)
    for row, weight, drift in bulk:
        for miss in range(1 << len(light)):
            w = weight + sum(q for i, (_, q) in enumerate(light) if miss >> i & 1)
            delta = drift + 16*miss.bit_count()
            assert (w, delta) != (2*level, 0)
            if (w, delta) < (2*level, 0):
                edges.append(row | {n+i for i in range(len(light)) if not miss >> i & 1})
    for row in edges:
        row.update(range(start, len(edges)))
    assert any(len(row) == len(edges) for row in edges[start:])
    vals.extend([0]*(len(edges)-n))
    return edges, vals


def exclusions(rows):
    """Match sufficient exclusions. Apply only after the earlier sieve."""
    # For (X,Y,Z) = (P only, Q only, both), read the permitted hit sets.
    o, x, y, z = ({h for v, h in rows if m == v} for m in range(4))
    if z == {0} and not y and x == {1, 3} and o == {0, 3}:
        return 'two distinguished points'
    # Find a first independent set D and residual independent set F.
    for d, g in [(1, 2), (3, 2), (3, 1)]:
        if not ({v for v, h in rows} == {0, d, g}):
            continue
        if (d, g) in rows and (g, 0) in rows and all(
                (h & d and (h & d) == d) if m == 0 else
                (h == g if m == d else h == 0) for m, h in rows):
            return 'two layers'
    if o != {3} or not (x and y and z):
        return None
    if z == {1} and x <= {0, 2} and y <= {0, 2}:
        if x == {0}:
            return 'B cross'
        if y == {0}:
            return 'B square'
    if x == {1} and y <= {0, 2} and z <= {0, 2}:
        if z == {0}:
            return 'C cross'
        if y == {0}:
            return 'C square'
    return None


def classify_all():
    tables = set()
    for f in range(16):
        pool = [(a+2*(f >> (2*a+i) & 1), i+2*j) for a, i, j in product(range(2), repeat=3)]
        for n in range(1, 9):
            tables.update(frozenset(t) for t in combinations(pool, n))
    verdict = {r: classify(r) for r in tables}
    catalogue = {}
    for r, kind in verdict.items():
        if kind in {'profile', 'strict'}:
            frame = profile_target(r) if kind == 'profile' else strict_target(r)
            check = save_frame(catalogue, frame)
            assert check == r
    for code, args in EXAMPLES.items():
        r = save_frame(catalogue, template(*args, as_frame=True))
        assert key(r) == code and verdict[r] == 'remaining'
        verdict[r] = 'marked'
    todo = sorted((r for r in verdict if verdict[r] == 'remaining'), key=key)
    assert len(todo) == 29
    for r in todo:
        result = exclusions(r)
        if result:
            verdict[r] = result

    def add(frame, source):
        r = save_frame(catalogue, frame)
        assert verdict[r] == 'remaining', (key(r), verdict[r], source)
        verdict[r] = source

    for t, joined in product((1, 2), (False, True)):
        add(small_layer(t, joined), 'finite layer')
    for n, joined in [(10, False), (10, True), (12, False)]:
        add(marked(n, joined), 'marked kernel')
    for regime in REGIMES:
        for e, f in [(1, 0), (0, 1), (1, 1)]:
            add(active_target(regime, e, f), 'regime '+regime)
    add(active_target('D', 1, 1, False), 'regime D')
    assert Counter(verdict[r] for r in todo) == {
        'two distinguished points': 1, 'two layers': 3,
        'B cross': 3, 'B square': 1, 'C cross': 2, 'C square': 2,
        'finite layer': 4, 'marked kernel': 3,
        'regime D': 4, 'regime B': 3, 'regime C': 3}
    assert 'remaining' not in verdict
    assert set(catalogue) == {key(r) for r in verdict if verdict[r] in POSITIVE}
    for r in verdict:
        if key(r) in catalogue:
            catalogue[key(r)]['construction'] = verdict[r]
    return verdict, todo, catalogue


POSITIVE = {'profile', 'strict', 'marked', 'finite layer', 'marked kernel',
            'regime D', 'regime B', 'regime C'}


@lru_cache(maxsize=1)
def positive_tables():
    verdict, _, _ = classify_all()
    return sorted([r for r, v in verdict.items() if v in POSITIVE], key=key)


def parse(a):
    if a == 'p':
        return a
    if (not isinstance(a, (tuple, list)) or not a or not isinstance(a[0], str)
            or len(a) != {'and': 3, 'not': 2, 'dia': 2, 'U': 2}.get(a[0])):
        raise ValueError("Use p and the operators and, not, U, dia with their usual arities.")
    return (a[0], *map(parse, a[1:]))


def operands(a):
    if a == 'p':
        return set()
    sub = set().union(*(operands(x) for x in a[1:]))
    return sub | {a[1]} if a[0] == 'dia' else sub


def countertable(formula):
    """Return (support, polarity) for a failure, or None for almost sure validity.

    Evaluate diamonds only when the input set is a known column or a
    constant. This never assumes the unrestricted accessibility relation
    is determined by a two-column support.
    """
    a = parse(formula)
    if len(operands(a)) > 2:
        raise ValueError("The result covers at most two different diamond operands.")
    for table in positive_tables():
        cols = [frozenset(r for r in table if r[0] & bit) for bit in (1, 2)]
        hits = [frozenset(r for r in table if r[1] & bit) for bit in (1, 2)]
        lookup = {frozenset(): frozenset(), table: table}
        for col, hit in zip(cols, hits, strict=True):
            assert col not in lookup or lookup[col] == hit
            lookup[col] = hit
        for polarity in (True, False):
            def evaluate(t):
                if t == 'p':
                    return cols[0] if polarity else table - cols[0]
                s = evaluate(t[1])
                if t[0] == 'dia':
                    return lookup[s]
                if t[0] == 'not':
                    return table - s
                if t[0] == 'U':
                    return table if s == table else frozenset()
                return s & evaluate(t[2])
            try:
                if evaluate(a) != table:
                    return key(table), polarity
            except KeyError:
                continue
    return None


def mass_audit():
    # Exact distribution of (miss P, hit P but miss Q) for each placement
    # of the three groups. Exhaust the row bits including loops.
    checks = 0
    for regime, (labels, _, _) in REGIMES.items():
        for a, b, c in product(range(1, 4), repeat=3):
            vals = [labels[0]]*a + [labels[1]]*b + [labels[2]]*c
            counts = Counter(union(v for i, v in enumerate(vals) if row >> i & 1)
                             for row in range(1 << len(vals)))
            p = a+c
            q = {'D': b, 'B': b+c, 'C': b+a}[regime]
            free = {'D': p, 'B': a, 'C': c}[regime]
            assert counts[0] + counts[2] == 2**b
            assert counts[0] == 1
            assert counts[1] == 2**(len(vals)-q) - 2**(len(vals)-q-free)
            assert p+b == len(vals)
            checks += 1
    print(f"Exact row masses checked on {checks} placements.")


def support_formula(table):
    """Negate an exact support description using p and Q=f(p,diamond p)."""
    def conjunction(args):
        out = ('not', ('and', 'p', ('not', 'p')))
        for term in args:
            out = ('and', out, term)
        return out

    def match(bits, terms):
        return conjunction(t if bits >> i & 1 else ('not', t) for i, t in enumerate(terms))

    selected = {2*(m & 1) + (h & 1) for m, h in table if m & 2}
    q = ('not', conjunction(('not', match(i, [('dia', 'p'), 'p'])) for i in selected))
    clauses = []
    for m, h in product(range(4), repeat=2):
        exact = match(m+4*h, ['p', q, ('dia', 'p'), ('dia', q)])
        empty = ('U', ('not', exact))
        clauses.append(('not', empty) if (m, h) in table else empty)
    return ('not', conjunction(clauses))


def check_serialization(catalogue):
    """Independently interpret each support formula on its exported adjacency masks."""
    for code, record in catalogue.items():
        m = record['membership']
        n = len(m)
        full = (1 << n)-1
        rows = [int(s, 16) for s in record['successors_hex']]
        assert len(rows) == n and all(0 < r <= full for r in rows)
        assert all(0 <= col < 4 for col in m)
        p = sum(1 << i for i, col in enumerate(m) if col & 1)
        table = {(j, int(h)) for j, slot in enumerate(code.split('/'))
                 for h in slot if h != '-'}

        @lru_cache(maxsize=None)
        def evaluate(a):
            if a == 'p':
                return p
            val = evaluate(a[1])
            if a[0] == 'not':
                return full ^ val
            if a[0] == 'and':
                return val & evaluate(a[2])
            if a[0] == 'dia':
                return sum(1 << i for i, row in enumerate(rows) if row & val)
            assert a[0] == 'U'
            return full if val == full else 0

        assert evaluate(support_formula(table)) == 0, code
        evaluate.cache_clear()


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    if sys.argv[1:] == ['--catalogue']:
        print(json.dumps(classify_all()[2], sort_keys=True, separators=(',', ':')))
        return
    if len(sys.argv) > 1:
        result = countertable(json.loads(sys.argv[1]))
        print("Almost surely valid" if result is None else f"Failure support and polarity: {result}")
        return
    verdict, todo, catalogue = classify_all()
    sizes = {k: len(v['membership']) for k, v in catalogue.items()}
    assert max(sizes.values()) == 748
    check_serialization(json.loads(json.dumps(catalogue)))
    print(f"Verified {len(sizes)} concrete targets with at most {max(sizes.values())} points.")
    for i, r in enumerate(todo, 1):
        print(i, key(r), verdict[r], sizes.get(key(r), ''))
    assert len(verdict) == 2400 and len(positive_tables()) == 237
    print("2400 supports: 2163 negligible, 237 recurrent (using the hand estimates).")
    mass_audit()
    for r in todo:
        result = countertable(support_formula(r))
        assert (result is not None) == (verdict[r] in POSITIVE), key(r)
    print('All 29 exact support formulas checked by the decision procedure.')
    assert countertable(['dia', 'p']) is not None
    assert countertable(['dia', ['not', ['and', 'p', ['not', 'p']]]]) is None
    assert countertable(['not', ['and', ['U', 'p'], ['not', ['dia', 'p']]]]) is None
    try:
        countertable(['dia', ['dia', ['dia', 'p']]])
    except ValueError:
        pass
    else:
        raise AssertionError("A third operand must be rejected.")


if __name__ == '__main__':
    main()
