"""Check the critical-window mean, not the full finite image probability."""
from math import exp, expm1, log, log1p, pi, sqrt

from five_point_oscillation import mean


def poisson_mean(s, lam):
    # s times the Poisson mass at s, with Stirling's first correction.
    delta = (lam-s)/s
    return exp(0.5*log(s/(2*pi)) + s*(log1p(delta)-delta) - 1/(12*s))


def check(target):
    mu = -log1p(-target)
    c = -2*log(mu*sqrt(2*pi))
    for s in (48, 64, 128, 256):
        lam = s + sqrt(s*(log(s)+c))
        n = int(lam*2**s)
        exact_formula = mean(n, s)
        approx = poisson_mean(s, n/2**s)
        if abs(log(exact_formula/approx)) > 3*s/2**s + 1/(360*s**3) + 1e-11:  # allow log-sum roundoff
            raise AssertionError((target, s, exact_formula, approx))
    for s in (10**4, 10**6, 10**8):
        lam = s + sqrt(s*(log(s)+c))
        proxy = -expm1(-poisson_mean(s, lam))
        print(f'target={target:.2f} s={s} mean-based proxy={proxy:.6f}')
    if abs(proxy-target) > 0.002:
        raise AssertionError((target, proxy))


if __name__ == '__main__':
    for target in (0.1, 0.5, 0.9):
        check(target)
