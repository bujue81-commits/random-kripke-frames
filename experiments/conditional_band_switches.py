"""Compare all three exact masses across one complete label band."""
from fractions import Fraction
from itertools import groupby

from conditional_star_budget import scaled_masses
from linear_budget_words import exact_budget_flags
from linear_surplus_budget import surplus


def scan(m, z):
    start, stop = 2**m, 2**(m+1)
    flags = exact_budget_flags(start, stop, m, surplus)
    winners = []
    for r, flag in enumerate(flags, start):
        weights, double_center, pair = scaled_masses(r + surplus(r), m + int(flag), z)
        masses = {'D': sum(weights), 'U': double_center, 'V': pair}
        ranking = sorted(masses, key=masses.get, reverse=True)
        if masses[ranking[0]] == masses[ranking[1]]:
            raise AssertionError(('tie', r))
        winners.append(ranking[0])
    pos = start
    for family, group in groupby(winners):
        length = sum(1 for _ in group)
        print(f'{pos}..{pos+length-1}: {family}')
        pos += length


if __name__ == '__main__':
    scan(10, Fraction(49054, 100000))
