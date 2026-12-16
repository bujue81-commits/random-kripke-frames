"""Exact small checks and log-scale diagnostics for the marked-set proof."""
from math import comb, exp, lgamma, log, log1p, pi, sqrt

from five_point_census import canonical, blocked_witness


def check_patterns():
    for extra in (False, True):
        rows = [[1]*5 for _ in range(5)]
        for i in (1, 2, 3, 4):
            rows[i][1] = 0
            if i != 4:
                rows[i][2] = 0
        if extra:
            rows[1][3] = 0
        expected = '0001001100110111' if extra else '0011001100110111'
        assert canonical(rows) == expected and blocked_witness(rows) == extra
    for k in range(2, 10):
        for extra in (False, True):
            passed = sum(bool(bits >> 1) or (bits == 0 and not (extra and reverse))
                         for bits in range(2**k) for reverse in range(2))
            assert passed == 2**(k+1) - (3 if extra else 2)


def mean(n, k):
    q = 2.0**(-k)
    return exp(log(k) + log(comb(n, k)) - k*k*log(2) + (n-k)*log1p(-q))


if __name__ == '__main__':
    check_patterns()
    for s in (16, 32, 64, 128, 256):
        peak = mean(s*2**s, s)
        trough = 3*s*2**(s-1)
        # For k>2s, n*2^-k < 1/2, so the tail is at most
        # sum k/(2^k k!) <= 2 / (2^(2s+1) (2s)!).
        tail = exp(-2*s*log(2) - lgamma(2*s+1))
        bound = sum(mean(trough, k) for k in range(2, 2*s+1)) + tail
        print(f's={s}, peak mean / sqrt(s/(2pi))={peak/sqrt(s/(2*pi)):.6f}, '
              f'trough union bound (approx)={bound:.5g}')
