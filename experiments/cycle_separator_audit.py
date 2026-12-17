"""Finite tests for MISSING_EDGES.tex, using just the standard library.

Compile the actual names and formulas into a DAG. Compare singleton, cost,
and countermodel assertions. Separately exhaust four-point relations by
two constructions: a variable valuation and a labelled set partition.
"""
from itertools import combinations, product

from missing_cycle_logic import cycle, restore

MODES = {"dia", "box", "all"}


def build(m, variables, universal):
    """One shared node per syntactically distinct subformula, children first."""
    index, code = {}, []

    def node(op, *args):
        key = op, args
        if key not in index:
            index[key] = len(code)
            code.append(key)
        return index[key]

    names = [None]*m
    colours = [0]*(m+1)
    capacity = (1 << variables)-1
    h = (m+capacity-1)//capacity
    for colour, start in enumerate(range(0, m, h), 1):
        endpoint = min(start+h, m)-1
        colours[endpoint] = colour
        bits = [node("atom", j) for j in range(variables)]
        tests = [b if colour >> j & 1 else node("not", b) for j, b in enumerate(bits)]
        names[endpoint] = tests[0] if variables == 1 else node("and", *tests)
        for j in reversed(range(start, endpoint)):
            names[j] = node("not", node("dia", names[j+1]))
    hit = [node("dia", a) for a in names]
    exclusive = [node("not", node("and", i, j)) for i, j in combinations(names, 2)]
    eqs = [node("iff", names[i-1], node("not", hit[i])) for i in range(m)]
    H = node("and", *exclusive, *eqs)
    check = node("all", H) if universal else node("box", node("box", H))
    node("not", node("and", node("and", *hit), check))
    return code, names, colours


def evaluate(code, rows, colours):
    universe = set(range(len(rows)))
    values = []
    for op, args in code:
        if op == "atom":
            val = {j for j, c in enumerate(colours) if c >> args[0] & 1}
        elif op == "and":
            val = universe.intersection(*(values[a] for a in args))
        elif op == "not":
            val = universe - values[args[0]]
        elif op == "iff":
            val = universe - (values[args[0]] ^ values[args[1]])
        elif op == "dia":
            val = {x for x, row in enumerate(rows) if row & values[args[0]]}
        elif op == "box":
            val = {x for x, row in enumerate(rows) if row <= values[args[0]]}
        else:
            assert op == "all"
            val = universe if values[args[0]] == universe else set()
        values.append(val)
    return values


def check_syntax():
    total = 0
    for m, v, u in product(range(2, 41), range(1, 7), (False, True)):
        code, names, colours = build(m, v, u)
        depth = []
        for op, args in code:
            depth.append(0 if op == "atom" else
                         max(depth[j] for j in args) + int(op in MODES))
        q = 1 << v
        kappa = 1 if u else 2
        assert depth[-1] == (m+q-2)//(q-1) + kappa
        assert sum(op in MODES for op, _ in code) == m+kappa
        values = evaluate(code, cycle(m), colours)
        assert all(values[a] == {j} for j, a in enumerate(names))
        # At the centre alone every peripheral point is visible.
        assert values[-1] == set(range(m))
        total += 1
    print(f"{total} constructed formulas, singleton names and both costs checked")


def check_family():
    total = 0
    for k, m, u in product(range(2, 8), range(2, 8), (False, True)):
        frame = cycle(k)
        code, _, _ = build(m, 1, u)
        for i in range(-1, k):
            rows = frame if i == -1 else restore(frame, i)
            failures = 0
            for colours in product((0, 1), repeat=k+1):
                failures += len(evaluate(code, rows, colours)[-1]) != k+1
                total += 1
            assert failures == (k if m == k and i == -1 else 0), (k, m, u, i)
    print(f"{total} one-variable valuations on cycles and repairs")


def by_partition(n, m):
    """Generate relations and falsifying points directly from the row constraints."""
    failures = {}
    for assignment in product(range(m+1), repeat=n):
        if len(set(assignment)) != m+1:
            continue
        blocks = [sum(1 << x for x in range(n) if assignment[x] == i)
                  for i in range(m+1)]
        choices = []
        for label in assignment:
            gap = (label+1) % m if label < m else None
            choices.append([row for row in range(1 << n)
                            if all(bool(row & blocks[i]) == (i != gap)
                                   for i in range(m))])
        for rows in product(*choices):
            failures[rows] = failures.get(rows, 0) | blocks[m]
    return failures


def by_letter(n, m, rows):
    """Evaluate the universal formula by iterating negated diamond on bit masks."""
    full = (1 << n)-1
    miss = [sum(1 << j for j, r in enumerate(rows) if not r & mask)
            for mask in range(full+1)]
    result = 0
    for last in range(1, full+1):
        seen = value = last
        for _ in range(m-1):
            value = miss[value]
            if not value or seen & value:
                break
            seen |= value
        else:
            if miss[value] == last:
                result |= full ^ seen
    return result


def check_all_frames():
    n = 4
    for m in (2, 3):
        expected = by_partition(n, m)
        two_step = rejected = 0
        for rows in product(range(1 << n), repeat=n):
            actual = by_letter(n, m, rows)
            assert expected.get(rows, 0) == actual
            # All second-step endpoints must be reachable from every point.
            if all(any(r & (1 << j) and rows[j] & (1 << y) for j in range(n))
                   for y in range(n) for r in rows):
                two_step += 1
                rejected += bool(actual)
        print(f"m={m}: {len(expected)} of {1 << (n*n)} frames fail the universal "
              f"formula, {rejected} of {two_step} with universal two-step relation")


if __name__ == "__main__":
    check_syntax()
    check_family()
    check_all_frames()
