"""Finite Craig interpolation certificates for CRAIG_DEPTH.md.

Run without arguments to replay the checks. The printed JSON from
--certificate contains the implications, valuations, and quotient maps.
"""
from itertools import product
import json
from pathlib import Path
import sys

from phase_separation import evaluate, inspect, target

RESULT = Path(__file__).with_name('results')/'craig_depth.json'


def neg(a):
    return ('not', a)


def both(a, b):
    return ('and', a, b)


def dia(a):
    return ('dia', a)


def arrow(a, b):
    return neg(both(a, neg(b)))


def split(c, j):
    return both(dia(neg(dia(both(c, neg(j))))), dia(neg(dia(both(c, j)))))


A = split(neg('p'), 'q')
B = neg(split('p', 'r'))
C = both(dia(both('p', 'q')), dia(both('p', neg('q'))))
ACTIVE = ('or', 'p', 'r')
RULE = both(arrow(ACTIVE, neg(dia(ACTIVE))), arrow(dia('p'), dia(both('r', neg('p')))))
D = dia(dia(neg(RULE)))


def profile():
    # Two old points with no mutual edges or loops. The other sixteen
    # points are all pairs of incoming and outgoing vectors on the old part.
    labels = list(product(range(4), repeat=2))
    old = [sum(1 << (j+2) for j, (incoming, _) in enumerate(labels) if incoming >> i & 1)
           for i in range(2)]
    clique = (1 << 18)-4
    return old+[clique | outgoing for _, outgoing in labels]


def vertices(mask, n):
    return [i for i in range(n) if mask >> i & 1]


def adjacency(rows):
    return [vertices(h, len(rows)) for h in rows]


def project(rows, codes, image):
    assert set(codes) == set(range(len(image)))
    assert len(codes) == len(rows)
    for x, row in enumerate(adjacency(rows)):
        assert {codes[y] for y in row} == set(vertices(image[codes[x]], len(image)))


def witness(rows, val, point, f, desired, codes, quotient, true_code):
    project(rows, codes, quotient)
    assert [x for x, c in enumerate(codes) if c == true_code] == vertices(val['p'], len(rows))
    assert bool(evaluate(f, rows, val) >> point & 1) == desired
    return {'world': point, 'true_at': {j: vertices(m, len(rows)) for j, m in val.items()},
            'projection': codes, 'truth': desired}


def certificate():
    rows = profile()
    all_points = (1 << len(rows))-1
    p = rows[0] & rows[1]
    complete = [3, 3]
    left = witness(rows, {'p': p, 'q': rows[0]}, 17, A, True,
                   [(p >> x) & 1 for x in range(18)], complete, 1)
    right = witness(rows, {'p': all_points ^ p, 'r': rows[0]}, 5, B, False,
                    [1-((p >> x) & 1) for x in range(18)], complete, 1)
    assert left['projection'][17] == right['projection'][5] == 1
    marked = target(1)[0]
    reduced = [3, 7, 3]
    copy = witness(rows, {'p': 3, 'q': 1}, 5, C, True,
                   [2, 2]+[int(h & 3 != 0) for h in rows[2:]], reduced, 2)
    single = witness(marked, {'p': 4, 'r': 1}, 4, D, False, [0, 0, 2, 0, 1], reduced, 2)
    assert copy['projection'][5] == single['projection'][4] == 1
    for f, g, depths in ((A, B, (2, 2)), (C, D, (1, 3))):
        l, r = inspect(f), inspect(g)
        assert (l[1], r[1]) == depths and not l[2] and not r[2]
        assert l[0] & r[0] == {'p'}
    return {'edges': {'profile': adjacency(rows), 'marked': adjacency(marked)},
            'depth_two': {'a': A, 'b': B, 'quotient': adjacency(complete),
                          'a_on_profile': left, 'b_on_profile': right},
            'depth_one_three': {'a': C, 'b': D, 'quotient': adjacency(reduced),
                                'a_on_profile': copy, 'b_on_marked': single}}


def four_below(rows):
    for neigh in adjacency(rows):
        for i, j, k, l in product(neigh, repeat=4):
            if not rows[i] & rows[j] & rows[k] & rows[l]:
                return False
    return True


def correspondence():
    # Quantify over every valuation. At each shared colour p, union over
    # q for the antecedent and over r for failure of the consequent.
    n = 3
    full = (1 << n)-1
    valid = 0
    for rows in product(range(1 << n), repeat=n):
        failure = 0
        for p in range(1 << n):
            left = bad = 0
            for private in range(1 << n):
                left |= evaluate(A, rows, {'p': p, 'q': private})
                bad |= full ^ evaluate(B, rows, {'p': p, 'r': private})
            failure |= left & bad
        assert four_below(rows) == (not failure)
        valid += int(not failure)
    return valid


def audit():
    data = certificate()
    assert json.loads(json.dumps(data)) == json.loads(RESULT.read_text('utf-8'))
    print('Both finite certificates, four quotient maps and exact depths checked.')
    count = correspondence()
    print('Local four-successor correspondence on all 512 three-point frames:', count, 'valid.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    if sys.argv[1:] == ['--certificate']:
        print(json.dumps(certificate(), ensure_ascii=False))
    elif len(sys.argv) == 1:
        audit()
    else:
        raise ValueError('Use --certificate or no arguments.')
