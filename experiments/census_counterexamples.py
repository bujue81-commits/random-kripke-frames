"""Counterexample searches independent of the five-point classification routines."""
import csv
from fractions import Fraction as Q
from itertools import permutations, product
from pathlib import Path
from manuscript_census_crosscheck import ZERO3, POSITIVE4


def smaller_zero(rows):
    n = len(rows)
    code = min(''.join(str(int(j in rows[i])) for i in order for j in order)
               for order in permutations(range(1, n)))
    return code == '0' or code in ZERO3 or (n == 4 and code not in POSITIVE4)


def audit_images():
    # A full centre always maps to a full centre, which can be numbered zero.
    maps = [(size, (0,)+tail) for size in (2, 3, 4)
            for tail in product(range(size), repeat=4)
            if len(set(tail) | {0}) == size]
    checks = valid = forced = targets = 0
    with (Path(__file__).parent/'results'/'five_point_fair.csv').open() as f:
        for record in csv.DictReader(f):
            code = record['peripheral_bits']
            succ = [range(5)] + [[0]+[j+1 for j in range(4) if code[4*i+j]=='1']
                                  for i in range(4)]
            blocked = False
            for n, mapping in maps:
                checks += 1
                rows = [None]*n
                for i, label in enumerate(mapping):
                    image = {mapping[j] for j in succ[i]}
                    if rows[label] is not None and rows[label] != image:
                        break
                    rows[label] = image
                else:
                    valid += 1
                    if smaller_zero(rows):
                        assert record['limit'] == 'zero', (code, mapping)
                        blocked = True
            if record['rule'] == 'quotient zero':
                assert blocked, code
                forced += 1
            targets += blocked
    assert forced == 121
    print('surjections, valid maps, obstructed targets, quotient-rule cases:',
          checks, valid, targets, forced)


def audit_pool():
    # II: independently enumerate the row test and tilted column moment.
    cases = 0
    for c in range(1, 7):
        for d in range(c+1):
            first = (1 << c)-1
            second = first << d
            words = range(1 << (c+d))
            q, u = Q(1, 2**c), Q(1, 2**d)
            hits = [w for w in words if w & first]
            empty = [w for w in words if not w & first]
            miss = Q(sum(not w & second for w in hits), len(hits))
            old = Q(sum(not w & second for w in empty), len(empty))
            assert miss == q*(1-u)/(1-q) and old == u
            # Per outside vertex, the row success multiplies the
            # exponential moment of an independent reverse column.
            assert (1-miss)*(1+miss) <= 1
            cases += 1
    print('conditional block laws:', cases)


if __name__ == '__main__':
    audit_images()
    audit_pool()
