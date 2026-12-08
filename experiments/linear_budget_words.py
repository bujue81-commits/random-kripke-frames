"""Check circular-gap coefficients and four-label windows by exact arithmetic."""
from collections import Counter
from fractions import Fraction
from math import ceil, gcd

from linear_surplus_budget import surplus
from spoke_cutoff_hierarchy import permits


def check_gap_products():
    comparisons = 0
    for d in range(2, 17):
        for p in range(1, d):
            if gcd(p, d) != 1:
                continue
            for length in range(2, d + 3):
                sites = [j*p % d for j in range(length)]
                points = sorted(set(sites))
                actual = Counter()
                for start in range(d):
                    for width in range(d):
                        word = tuple((z - start) % d <= width for z in sites)
                        if any(word) and not all(word):
                            actual[word] += 1
                expected = {}
                for i, first in enumerate(points):
                    inside = set()
                    for size in range(1, len(points)):
                        j = (i + size - 1) % len(points)
                        inside.add(points[j])
                        word = tuple(z in inside for z in sites)
                        left = (first - points[i-1]) % d
                        right = (points[(j+1) % len(points)] - points[j]) % d
                        expected[word] = left * right
                if actual != expected:
                    raise AssertionError((p, d, length))
                comparisons += len(expected)
    print('Mixed-word coefficients checked:', comparisons)


def half_surplus_band(m):
    # Bracket the unique solution of Phi(t)=1/2 using its positive series.
    low, high = Fraction(58281164, 10**8), Fraction(58281165, 10**8)
    def partial(t):
        return sum(t**k/(k+1) for k in range(1, 41))
    if not partial(low) + low**41/(1-low) < Fraction(1, 2) < partial(high):
        raise AssertionError('uncertified root interval')
    ends = []
    for k in (m, m+1):
        if ceil(high**(-k)) != ceil(low**(-k)):
            raise AssertionError('uncertified band endpoint')
        ends.append(ceil(high**(-k)))
    return tuple(ends)


def exact_budget_flags(start, stop, m, h_of_r):
    row = [1] + [0] * h_of_r(stop-1)
    flags = []
    for r in range(1, stop):
        for w in range(1, len(row)):
            row[w] += r * row[w-1]
        if r < start:
            continue
        h = h_of_r(r)
        if not permits(row, r, h, m) or permits(row, r, h, m+2):
            raise AssertionError((r, m, 'unexpected budget'))
        flags.append('1' if permits(row, r, h, m+1) else '0')
    return ''.join(flags)


def exact_words(start, stop, m, h_of_r):
    flags = exact_budget_flags(start, stop, m, h_of_r)
    return Counter(flags[i:i+4] for i in range(len(flags)-3))


if __name__ == '__main__':
    check_gap_products()
    start, stop = half_surplus_band(13)
    words = exact_words(start, stop, 13, lambda r: r//2)
    print('alpha=1/2, r in', (start, stop-1), sorted(words.items()))
    binary = exact_words(1024, 2048, 10, surplus)
    print('binary band m=10:', sorted(binary.items()))
