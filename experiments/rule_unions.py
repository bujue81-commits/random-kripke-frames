"""Three-letter rules beyond profiles and markFive.

The residual boundary is an unconditional finite calculation. The two
further sources of candidate witnesses rely on hand classifications.
"""
import csv
from itertools import product
from math import isqrt

from local_rules import RESULTS, index, read_code
from manuscript_census_crosscheck import POSITIVE4, ZERO3
from profile_rules import (avoiding, bits, blockers, five_rules, minimal_rules,
                           reduce_family, representatives, trace_rule, union)

FULL = (1 << 64) - 1


def inverse_tables():
    """Collect the minimal images of the proposed two-letter positive rules."""
    lines = (RESULTS / 'two_bit_rules.txt').read_text(encoding='utf-8').splitlines()
    old = [read_code(t) for t in lines[1:lines.index('')]]
    assert len(old) == 46
    images = set()
    for c, a, b in product(range(8), repeat=3):
        if c & ~(a & b):
            continue
        # Values on the empty mask, the two singletons and their union.
        f = [c, a, b, a | b]
        assert all(f[i | j] == f[i] | f[j] for i, j in product(range(4), repeat=2))
        for rows in old:
            images.add(union(1 << (8*f[m]+f[h]) for m, h in rows))
    return reduce_family(images)


def check_preimages(orbits, lifted):
    """Use the other two-letter boundary and all base/generator triples."""
    lines = (RESULTS / 'two_bit_rules.txt').read_text(encoding='utf-8').splitlines()
    zero = [index(read_code(t)) for t in lines[lines.index('')+2:]]
    assert len(zero) == 29
    substitutions = {(c, c | a, c | b, c | a | b)
                     for c, a, b in product(range(8), repeat=3)}
    assert len(substitutions) == 125
    positions = [tuple(8*x+y for x in f for y in f) for f in substitutions]
    for x in orbits:
        inverse = (sum(((x >> pos) & 1) << i for i, pos in enumerate(p)) for p in positions)
        assert (x in lifted) == any(outside_zero(t, zero) for t in inverse)


def outside_zero(t, maximal_zero):
    return all(t & ~z for z in maximal_zero)


def frame_codes():
    """Use the old census. The sole one-point positive graph is a profile."""
    yield '1'
    yield from sorted({f'{x:04b}' for x in range(16)} - ZERO3)
    yield from sorted(POSITIVE4)
    with (RESULTS / 'five_point_fair.csv').open(encoding='utf-8') as file:
        yield from (row['peripheral_bits'] for row in csv.DictReader(file)
                    if row['limit'] in ('one', 'oscillates'))


def successor_masks(code):
    # Vertex 0 is a centre. Row-major bits describe vertices 1 through n-1.
    width = isqrt(len(code))
    assert width**2 == len(code)
    return [(1 << (width+1))-1] + [
        1 + 2*int(code[i:i+width][::-1], 2) for i in range(0, len(code), width)]


def candidate_supports():
    """Enumerate all non-diagonal supports on candidate positive frames."""
    codes = list(frame_codes())
    supports = set()
    for n, expected in enumerate((1, 5, 12, 78), start=2):
        graphs = [successor_masks(code) for code in codes if len(code) == (n-1)**2]
        assert len(graphs) == expected
        for labels in product(range(8), repeat=n):
            hits = [0]
            for m in labels:
                hits += [v | m for v in hits]
            if labels[0] == hits[-1]:
                continue
            for graph in graphs:
                x = 0
                for m, neighbours in zip(labels, graph, strict=True):
                    h = hits[neighbours]
                    if m == h:
                        break
                    x |= 1 << (8*m+h)
                else:
                    supports.add(x)
    return supports


def outside(x, minima):
    return all(x & y != y for y in minima)


def audit():
    profiles = minimal_rules(3)
    five = set(five_rules(3))
    base = reduce_family(five | set(profiles))
    old = {FULL ^ x for x in blockers(profiles)}
    maxima = {FULL ^ x for x in blockers(base)}
    new = maxima - old
    assert (len(base), len(maxima), len(new)) == (1707, 5263, 468)
    assert len(representatives(new)) == 80
    assert not any(x in five for x in maxima)
    assert all(outside(x, base) for x in maxima)
    # Each missing bit completes a minimum, checking maximality directly.
    for x in maxima:
        missing = set(bits(FULL ^ x))
        for y in base:
            missing.discard(y & ~x)
        assert not missing
    print("Profiles and markFive together: 5263 maximal remaining rules, 468 newly maximal.")

    by_two = inverse_tables()
    assert len(by_two) == 479
    assert all(outside(trace_rule(u, v), by_two) for u, v in product((False, True), repeat=2))
    by_small = reduce_family(x for x in candidate_supports() if outside(x, base))
    assert len(by_small) == 855 and len(representatives(by_small)) == 149
    print("Further comparisons below depend on earlier hand classifications.")
    a = {x for x in maxima if not outside(x, by_two)}
    b = {x for x in maxima if not outside(x, by_small)}
    assert (len(a), len(b), len(maxima - a - b)) == (4142, 3959, 1112)
    orbits = set(representatives(maxima))
    assert len(orbits) == 900
    assert (len(orbits & a), len(orbits & b), len(orbits - a - b)) == (710, 680, 188)
    check_preimages(orbits, a)
    assert orbits & a == set(representatives(a))
    assert orbits & b == set(representatives(b))
    print("900 maximal orbits, 710 hit by two-letter substitution, 680 by the small census, "
          "188 missed by both.")
    combined = reduce_family(base + by_two + by_small)
    assert len(combined) == 2478
    rest = avoiding(combined, 64)
    assert rest == 116083249084082
    print(f"Rules containing none of the {len(combined)} combined minima: {rest}.")
    return (["rule                 new  two  small"]
            + [f"{x:016x}       {int(x in new)}    {int(x in a)}      {int(x in b)}"
               for x in sorted(orbits)])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    result = RESULTS / 'three_letter_residual.txt'
    assert audit() == result.read_text(encoding='utf-8').splitlines()
