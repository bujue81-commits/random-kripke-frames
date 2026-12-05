"""Exact finite and polynomial certificates for the third-spoke cutoff (Python 3)."""

from dataclasses import dataclass
from itertools import zip_longest


FIRST_SYMBOLIC_H = 120


def label_cutoff(h):
    return ((6 * h - 11) ** 2 - 12) // 9


def check_finite_range():
    # row[v] = S(r+v,r). Log-concavity in v reduces each r to two tests.
    row = [1] + [0] * (FIRST_SYMBOLIC_H - 1)
    last_r = label_cutoff(FIRST_SYMBOLIC_H)
    predicted = 3
    for r in range(1, last_r + 1):
        for v in range(1, len(row)):
            row[v] += r * row[v - 1]
        if r < 3:
            continue
        while label_cutoff(predicted) < r:
            predicted += 1
        first = 4 if r == 4 else predicted
        if r**3 * row[first - 3] < row[first - 1]:
            raise AssertionError((r, first, 'fails at the predicted threshold'))
        if first > 3 and r**3 * row[first - 4] >= row[first - 2]:
            raise AssertionError((r, first, 'passes below the predicted threshold'))
    print(f'Checked every r from 3 to {last_r} by integer Stirling recurrence.')


def add_coefficients(a, b):
    return tuple(x + y for x, y in zip_longest(a, b, fillvalue=0))


def multiply_coefficients(a, b):
    product = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            product[i + j] += x * y
    return tuple(product)


@dataclass(frozen=True)
class RationalPolynomial:
    """Unreduced integer polynomials, coefficients in ascending degree."""

    numerator: tuple
    denominator: tuple = (1,)

    @staticmethod
    def lift(value):
        return RationalPolynomial((value,)) if isinstance(value, int) else value

    def __add__(self, other):
        other = self.lift(other)
        left = multiply_coefficients(self.numerator, other.denominator)
        right = multiply_coefficients(other.numerator, self.denominator)
        return RationalPolynomial(add_coefficients(left, right),
                                  multiply_coefficients(self.denominator, other.denominator))

    __radd__ = __add__

    def __neg__(self):
        return RationalPolynomial(tuple(-x for x in self.numerator), self.denominator)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        other = self.lift(other)
        return RationalPolynomial(multiply_coefficients(self.numerator, other.numerator),
                                  multiply_coefficients(self.denominator, other.denominator))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.lift(other)
        return self * RationalPolynomial(other.denominator, other.numerator)

    def __rtruediv__(self, other):
        return self.lift(other) / self


def positive_on_half_line(value):
    # A positive constant term and nonnegative remaining coefficients suffice.
    for coeffs in (value.numerator, value.denominator):
        if coeffs[0] <= 0 or any(x < 0 for x in coeffs):
            raise AssertionError('Polynomial coefficient certificate failed')


def cutoff_polynomial(base):
    # floor(((6h-11)^2-12)/9) evaluated identically at h=base+3t.
    return RationalPolynomial((label_cutoff(base), 24 * base - 44, 36))


def second_moment(r):
    return 2 * (2 * r + 1) / (3 * r * (r + 1))


def bound_ratio(v, lo, hi, upper):
    n = v - 1
    d = 2 / (lo + 1)
    if upper:
        lower_previous = 1 + (n - 1) * second_moment(hi) * (1 - (n - 2) * d)
        third = 2 * n * (n - 1) / (lo * (lo + 1))
        nd = n * d
        return 1 + n * second_moment(lo) / lower_previous + third + nd * nd * nd / (1 - nd)

    nd_previous = (n - 1) * d
    upper_previous = 1 + (n - 1) * second_moment(lo) + nd_previous * nd_previous / (1 - nd_previous)
    third = 2 * n * (n - 1) / (hi * (hi + 1)) * (1 - nd_previous) * (1 - (n - 2) * d)
    return 1 + n * second_moment(hi) / upper_previous + third


def check_unbounded_range():
    intervals = 0
    for base in range(FIRST_SYMBOLIC_H, FIRST_SYMBOLIC_H + 3):
        h = RationalPolynomial((base, 3))
        v = h - 1
        cut = cutoff_polynomial(base)
        ranges = [
            (cutoff_polynomial(base - 1) + 1, cut - 16, True),
            (cut - 15, cut, True),
            (cut + 1, cut + 16, False),
            (cut + 17, cutoff_polynomial(base + 1), False),
        ]
        for lo, hi, upper in ranges:
            positive_on_half_line(hi - lo)
            positive_on_half_line(lo - 1)
            positive_on_half_line(lo + 1 - 2 * (v - 1))
            endpoint = hi if upper else lo
            factor = (endpoint + 1) * (endpoint + 1) / endpoint
            product = factor * bound_ratio(v, lo, hi, upper) * bound_ratio(v - 1, lo, hi, upper)
            target = 4 * v * (v - 1)
            positive_on_half_line(target - product if upper else product - target)
            intervals += 1
    print(f'All {intervals} polynomial interval certificates passed for every h >= {FIRST_SYMBOLIC_H}.')


if __name__ == '__main__':
    check_finite_range()
    check_unbounded_range()
