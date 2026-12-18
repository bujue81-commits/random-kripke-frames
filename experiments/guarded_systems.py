"""Boolean decision for the guarded fragment of paper/COLOUR_RECOVERY.md.

The asymptotic conclusion depends on Theorem 1 of that draft. A query
asks whether all global solutions satisfy the goal at every point.
"""
from itertools import product
import json
import sys


def validate(expr, names, need_guard):
    if type(expr) is str:
        if expr not in names:
            raise ValueError(f'Undefined letter {expr!r}.')
        if need_guard:
            raise ValueError(f'Unguarded letter {expr!r} in a right side.')
        return
    if type(expr) is not list or not expr or type(expr[0]) is not str:
        raise ValueError('Use an atom name or [operator, argument, ...].')
    op = expr[0]
    if op in ('and', 'or', 'implies', 'iff'):
        arity = 2
    elif op in ('not', 'dia', 'box', 'U'):
        arity = 1
    else:
        raise ValueError(f'Unknown operator {op!r}.')
    if len(expr) != arity+1:
        raise ValueError(f'{op} takes {arity} arguments.')
    for part in expr[1:]:
        validate(part, names, need_guard and op not in ('dia', 'box', 'U'))


def evaluate(expr, world):
    if type(expr) is str:
        return world[expr]
    op = expr[0]
    a = evaluate(expr[1], world)
    if op in ('dia', 'box', 'U'):
        return a
    if op == 'not':
        return not a
    b = evaluate(expr[2], world)
    return {'and': a and b, 'or': a or b, 'implies': not a or b, 'iff': a == b}[op]


def decide(query):
    if type(query) is not dict or set(query) != {'equations', 'goal'}:
        raise ValueError('Supply a JSON object with equations and goal.')
    eq, goal = query['equations'], query['goal']
    if type(eq) is not dict or not eq or not all(type(i) is str and i for i in eq):
        raise ValueError('Use a nonempty object indexed by nonempty letter names.')
    names = sorted(eq)
    for rhs in eq.values():
        validate(rhs, eq, True)
    validate(goal, eq, False)
    count = 0
    witness = None
    for values in product((False, True), repeat=len(names)):
        v = dict(zip(names, values, strict=True))
        if all(v[i] == evaluate(eq[i], v) for i in names):
            count += 1
            if witness is None and not evaluate(goal, v):
                witness = v
    return {'constant_solutions': count, 'almost_surely_valid_under_draft': witness is None,
            'reflexive_singleton_countervaluation': witness}


def audit():
    eq = {'p': ['not', ['dia', 'q']], 'q': ['not', ['dia', 'p']]}
    result = decide({'equations': eq, 'goal': ['iff', 'p', ['not', 'q']]})
    assert result['constant_solutions'] == 2 and result['almost_surely_valid_under_draft']
    result = decide({'equations': eq, 'goal': 'p'})
    assert result['reflexive_singleton_countervaluation'] == {'p': False, 'q': True}
    eq['q'] = ['dia', 'p']
    result = decide({'equations': eq, 'goal': 'p'})
    assert result['constant_solutions'] == 0 and result['almost_surely_valid_under_draft']
    assert decide({'equations': {'p': ['U', ['box', ['or', 'p', ['not', 'p']]]]},
                   'goal': ['dia', 'p']})['constant_solutions'] == 1
    for bad in ('p', ['and', ['dia', 'p'], 'p'], ['U', 'q'], ['not', 'p'], ['box']):
        try:
            decide({'equations': {'p': bad}, 'goal': 'p'})
        except ValueError:
            continue
        raise AssertionError(bad)
    # For a directed cycle of (possibly negated) right sides there are two
    # Boolean solutions for even parity and none for odd parity.
    checks = 0
    for d in range(1, 8):
        for signs in product((0, 1), repeat=d):
            eq = {}
            for i, flip in enumerate(signs):
                modal = [('dia', 'box', 'U')[i % 3], str((i+1) % d)]
                eq[str(i)] = ['not', modal] if flip else modal
            result = decide({'equations': eq, 'goal': '0'})
            assert result['constant_solutions'] == (0 if sum(signs) % 2 else 2)
            assert result['almost_surely_valid_under_draft'] == bool(sum(signs) % 2)
            checks += 1
    print('Guarded systems: examples, rejection tests and', checks, 'signed cycles.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    if len(sys.argv) == 1:
        audit()
    elif len(sys.argv) == 3 and sys.argv[1] == '--query':
        print(json.dumps(decide(json.loads(sys.argv[2])), ensure_ascii=False))
    else:
        raise ValueError('Use --query with a JSON object containing equations and goal.')
