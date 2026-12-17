"""Exact finite tests of the rooted construction, without random samples."""
from collections import Counter
from fractions import Fraction

from missing_cycle_logic import colourings, cycle


def check_moment():
    """All 2^16 frames, two singleton peripheral sets at 0 and 1.

    Fixing the sets removes the falling factorial. For a centre root choose 2.
    This tests the pass event before completing the ordinary centre column.
    """
    totals = {(i, x): Counter() for i in range(2) for x in range(3)}
    for code in range(1 << 16):
        rows = [(code >> (4*y)) & 15 for y in range(4)]
        if rows[0] & 3 != 1 or rows[1] & 3 != 2:
            continue
        for (i, x), counts in totals.items():
            if x == 2 and rows[x] & 3 != 3:
                continue
            for y in (2, 3):
                if y == x or rows[y] & 3 == 3:
                    continue
                if rows[y] & 3 != (1 << (1-i)) or rows[x] & (1 << y):
                    break
            else:
                counts[code.bit_count()] += 1

    checks = 0
    for (_, x), counts in totals.items():
        # An identity at 17 distinct points checks the whole polynomial
        # of degree at most 16, including the contributions from free bits.
        for numerator in range(1, 18):
            p = Fraction(numerator, 18)
            q = 1 - p
            e = int(x == 2)
            observed = sum(k * p**a * q**(16-a) for a, k in counts.items())
            predicted = q**2 * p**(2+2*e) * (p*(1-p*q))**(2-e)
            assert observed == predicted
            checks += 1
    return checks


def refine_local(models, types):
    table = {}
    result = []
    for rows, old in zip(models, types, strict=True):
        new = []
        for x, row in enumerate(rows):
            key = old[x], frozenset(old[y] for y in row)
            new.append(table.setdefault(key, len(table)))
        result.append(tuple(new))
    return result


def check_local(m, i, colours):
    # One point per ordinary class and one exceptional point. Exhaust
    # all visibility bits, including the optional exceptional self-loop.
    old = cycle(m)
    z = m + 1
    rows = old + (frozenset(range(z)) - {i},)
    models = [old]
    for mask in range(1 << (z+1)):
        models.append(tuple(row | {z} if mask >> j & 1 else row
                            for j, row in enumerate(rows)))
    types = [colours] + [colours + (colours[-1],)] * (len(models)-1)
    first = None
    checks = 0
    for depth in range(m+3):
        base = types[0]
        if first is None and base.count(base[i]) == 1:
            first = depth
        for mask, model in enumerate(types[1:]):
            if first is None or depth <= first:
                assert model[-1] == base[-1]
            if first is None or depth <= first+1:
                assert model[:-1] == base
            if first is None or depth <= first+2:
                for x in range(z):
                    if not mask >> x & 1:
                        assert model[x] == base[x]
                        checks += 1
        types = refine_local(models, types)
    return checks


if __name__ == '__main__':
    print("Exact pass probabilities:", check_moment())
    nchecks = sum(check_local(m, i, colours)
                  for m in range(2, 5) for i in range(m)
                  for colours in colourings(m+1, 4))
    print("Root type equalities:", nchecks)
