#!/usr/bin/env python3
"""Check the finite overlap identities used in the critical lattice-window proof."""

from fractions import Fraction
from itertools import combinations


def audit(vertices: int, fibres: int, size: int, theta: Fraction) -> tuple[int, int]:
    rho = 1 - theta
    miss = rho**size
    anchor = tuple(
        frozenset(range(i * size, (i + 1) * size)) for i in range(fibres)
    )
    candidates = [frozenset(s) for s in combinations(range(vertices), size)]
    outgoing_rows = []
    for mask in range(1 << vertices):
        neighbours = frozenset(i for i in range(vertices) if mask & (1 << i))
        weight = theta**len(neighbours) * rho**(vertices - len(neighbours))
        outgoing_rows.append((neighbours, weight))

    anchor_hits = [
        (row, weight) for row, weight in outgoing_rows if all(row & s for s in anchor)
    ]
    anchor_mass = sum(weight for _, weight in anchor_hits)
    assert anchor_mass == (1 - miss)**fibres

    anchor_squares = {(x, y) for s in anchor for x in s for y in s}
    row_miss_masses = {}
    deficits = {}
    for candidate in candidates:
        row_mass = sum(weight for row, weight in anchor_hits if not row & candidate)
        row_miss_masses[candidate] = row_mass

        intersections = [len(s & candidate) for s in anchor]
        formula = miss
        for overlap in intersections:
            formula *= 1 - rho**(size - overlap)
        assert row_mass == formula

        square = {(x, y) for x in candidate for y in candidate}
        deficit = size**2 - sum(overlap**2 for overlap in intersections)
        deficits[candidate] = deficit
        assert len(square - anchor_squares) == deficit
        largest_overlap = max(intersections)
        if 4 * largest_overlap > 3 * size:
            difference = size - largest_overlap
            assert deficit >= 2 * difference * (size - difference)
        else:
            assert 4 * (size**2 - deficit) <= 3 * size * sum(intersections)

    families_checked = 0
    for family in combinations(candidates, fibres):
        if len(frozenset.union(*family)) != fibres * size:
            continue
        families_checked += 1
        family_squares = {(x, y) for s in family for x in s for y in s}
        assert len(family_squares - anchor_squares) == sum(deficits[s] for s in family)

        unmatched = [s for s in family if all(4 * len(s & t) <= 3 * size for t in anchor)]
        hit_mass = sum(
            weight for row, weight in anchor_hits if all(row & s for s in unmatched)
        )
        bonferroni_bound = anchor_mass - sum(row_miss_masses[s] for s in unmatched)
        for first, second in combinations(unmatched, 2):
            both_miss = sum(
                weight for row, weight in anchor_hits if not row & (first | second)
            )
            assert both_miss <= miss**2
            bonferroni_bound += both_miss
        assert hit_mass <= bonferroni_bound

    return len(candidates), families_checked


def main() -> None:
    profiles = [(5, 1, 2), (7, 1, 5), (7, 2, 2), (7, 3, 2)]
    for theta in (Fraction(1, 5), Fraction(1, 2), Fraction(4, 5)):
        counts = [audit(*profile, theta) for profile in profiles]
        row_cases = sum(row_cases for row_cases, _ in counts)
        family_cases = sum(family_cases for _, family_cases in counts)
        print(f"theta={theta}: {row_cases} row-miss and {family_cases} family cases passed")


if __name__ == "__main__":
    main()
