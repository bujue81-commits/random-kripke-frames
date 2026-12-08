"""Exact finite comparison of golden-surplus budget windows with circular blocks."""
from fractions import Fraction
from math import ceil, isqrt

from linear_budget_words import exact_budget_flags


def surplus(r):
    return (isqrt(5*r*r) - r) // 2


def band(m):
    lo, hi = Fraction(65152564, 10**8), Fraction(65152565, 10**8)
    def partial(t):
        return sum(t**j / (j+1) for j in range(1, 61))
    # alpha is the positive root of alpha²+alpha=1.
    upper = partial(lo) + lo**61 / (1-lo)
    lower = partial(hi)
    if not upper**2 + upper < 1 < lower**2 + lower:
        raise AssertionError('invalid tilt bracket')
    ends = []
    for k in (m, m+1):
        if ceil(lo**(-k)) != ceil(hi**(-k)):
            raise AssertionError('ambiguous endpoint')
        ends.append(ceil(lo**(-k)))
    return ends


def circular_words(length):
    # Compare {i alpha} and {j alpha} by their disjoint rational brackets.
    scale = 10**9
    lower = surplus(scale)
    positions = sorted((j*lower - scale*surplus(j), j) for j in range(length))
    for (x, i), (y, _) in zip(positions, positions[1:]):
        if x+i >= y:
            raise AssertionError('ambiguous circular order')
    order = [j for _, j in positions] * 2
    words = {'0'*length, '1'*length}
    for start in range(length):
        word = ['0'] * length
        for j in order[start:start+length-1]:
            word[j] = '1'
            words.add(''.join(word))
    return words


if __name__ == '__main__':
    m = 16
    start, stop = band(m)
    flags = exact_budget_flags(start, stop, m, surplus)
    first = flags.index('1')
    last = flags.rindex('0')
    print('band, first high, last low:', (start, stop-1), start+first, start+last)
    for length in (2, 3, 4, 5, 8, 12, 24, 48):
        observed = {flags[i:i+length] for i in range(len(flags)-length+1)}
        circle = circular_words(length)
        if len(circle) != length*(length-1)+2:
            raise AssertionError(length)
        if len(observed) > 2 + max(0, last-first+length+1):
            raise AssertionError('mixed-start bound')
        print(length, 'actual, circular, missing, extra:', len(observed), len(circle),
              len(circle-observed), len(observed-circle))
