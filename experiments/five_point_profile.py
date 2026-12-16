"""Poisson diagnostics for the left window, not finite mapping probabilities."""
from math import ceil, erfc, exp, expm1, log, log2, pi, sqrt

from five_point_limit_set import poisson_mean


def check(s, c):
    t = sqrt((log(s)-log(log(s)))/2+c)
    lam = s-t*sqrt(s)
    base = poisson_mean(s, lam)
    mass = base/s
    h = ceil(3*log2(s))
    # Sum from s upwards by the Poisson recurrence.
    upper = lower = 0.0
    for j in range(s+1):
        upper += mass
        if j >= h:
            lower += mass
        mass *= lam/(s+j+1)
        if mass/(1-lam/(s+j+1)) < 1e-13*lower:
            break
    normal = erfc(t/sqrt(2))/2
    profile = sqrt(s/(2*pi))*exp(-t*t/2)*normal
    limit = exp(-c)/(sqrt(2)*pi)
    assert 0 < lower <= upper
    err = max(abs(base*x/profile-1) for x in (lower, upper))
    print(f'{s=} {c=} relative gap to profile={err:.6g}')
    return err


if __name__ == '__main__':
    for c in (-1, 0, 1):
        gaps = [check(s, c) for s in (10**4, 10**6, 10**8)]
        assert gaps[0] > gaps[1] > gaps[2] and gaps[2] < 0.04
        # Large log(s) without forming s. Evaluate the scaled normal tail.
        L = 1000
        t = sqrt((L-log(L))/2+c)
        H = exp((L-t*t)/2)*erfc(t/sqrt(2))/(2*sqrt(2*pi))
        limit = exp(-c)/(sqrt(2)*pi)
        assert abs(H/limit-1) < 0.005
        print(f'profile proxy={-expm1(-H):.6f} limit={-expm1(-limit):.6f}')
