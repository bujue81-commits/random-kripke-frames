"""Cross-check shared operands and the direction of cycle-theory inclusion."""
from itertools import product

from cycle_separator_audit import build, evaluate
from missing_cycle_logic import cycle


def translated(code, nodes):
    """Intern each formula into the same table, expanding local boxes."""
    def intern(op, *args):
        return nodes.setdefault((op, args), len(nodes))

    ids = []
    local = set()
    for op, args in code:
        if op == 'atom':
            assert args == (0,)
            ids.append(intern(op, *args))
            continue
        children = tuple(ids[i] for i in args)
        if op == 'box':
            operand = intern('not', *children)
            local.add(operand)
            ids.append(intern('not', intern('dia', operand)))
        else:
            if op == 'dia':
                local.add(children[0])
            ids.append(intern(op, *children))
    return local


def check(universal, bound=6):
    pool = {}
    tests = []
    # Each entry records all lengths whose frames refute a generator.
    bad = []
    for m in range(1, bound+1):
        code, _, _ = build(m, 1, universal)
        tests.append(translated(code, pool))
        refutations = 0
        for k in range(1, bound+1):
            rows = cycle(k)
            failures = sum(len(evaluate(code, rows, val)[-1]) < k+1
                           for val in product((0, 1), repeat=k+1))
            if failures:
                refutations |= 1 << (k-1)
            assert failures == (k if k == m else 0)
        bad.append(refutations)

    masks = range(1 << bound)
    countermodels = []
    costs = []
    for choice in masks:
        shared = set()
        excluded = 0
        for i in range(bound):
            if choice >> i & 1:
                shared.update(tests[i])
                excluded |= bad[i]
        countermodels.append(excluded)
        costs.append(len(shared))
        assert excluded == choice
        if universal:
            assert len(shared) == choice.bit_length()
    for source, target in product(masks, repeat=2):
        missing = target & ~source
        assert countermodels[target] & ~(countermodels[source] | countermodels[missing]) == 0
        # Compare the explicit construction against every alternative subset
        # of these generators. Arbitrary other helpers are handled in Lean.
        if universal:
            best = min(costs[x] for x in masks
                       if not countermodels[target] & ~(countermodels[source] | countermodels[x]))
            assert costs[missing] == best == missing.bit_length()
    return len(masks)**2


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    pairs = sum(check(u) for u in (False, True))
    print(f"Checked {pairs} ordered theory pairs across both languages, lengths 1 to 6.")
