"""Exact conditional masses for two adjacent label counts at a common edge law."""
from fractions import Fraction
from math import comb

from linear_surplus_budget import surplus
from spoke_cutoff_hierarchy import diagonal, permits


def scaled_masses(M, j, z, a=2, loop=Fraction(1, 2)):
    b = (1-z)/(1+2*a)
    s = a*b
    A = b*(1-z)
    K = b+2*s*loop
    H = K+z*loop**2
    weights = [comb(M, i)*a**i for i in range(j+1)]
    double_center = M*H/(2*loop**2*b)*((1-z)/z)**(M-1)
    pair = comb(M, 2)*A*K/(loop**2*z*b**2)
    return weights, double_center, pair


def report(r, z):
    h = surplus(r)
    M = r + h
    row = diagonal(r, h - 1)
    j = max(k for k in range(1, h + 1) if permits(row, r, h, k))
    a = 2
    weights, double_center, pair = scaled_masses(M, j, z, a)
    star = sum(weights)
    total = star + double_center + pair
    rho = Fraction(j, a*(M-j+1))
    if not 1-rho <= Fraction(weights[-1], star) <= 1/(1+rho):
        raise AssertionError((r, j))
    print(f'r={r} z={float(z):.5f} J={j} '
          f'full|star={float(Fraction(weights[-1],star)):.8f} '
          f'full-star|E={float(weights[-1]/total):.8f} '
          f'double|E={float(double_center/total):.8f}')


if __name__ == '__main__':
    for z in (Fraction(1, 2), Fraction(49054, 100000)):
        for r in (1117, 1118):
            report(r, z)
