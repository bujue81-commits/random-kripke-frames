"""Rational certificate for the finite example in TRANSFER_WINDOW.md.

Only integer and Fraction operations are used in the bounds. The analytic
inequalities, meanings of the terms and independence hypotheses are in the note.
"""
from fractions import Fraction as Q
from math import comb

D = 256
N = 47105 << D
R = 560
J = 8
CUT = 80
U = Q(1, 1 << D)


def log_two_bounds():
    # log 2 = 2 atanh(1/3). Bound the remainder by a geometric series.
    terms = 14
    lo = 2 * sum(Q(1, (2*i + 1) * 3**(2*i + 1)) for i in range(terms))
    hi = lo + Q(9, 4 * 3**(2*terms + 1))
    return lo, hi


LO, HI = log_two_bounds()


def exp2_upper(coefficient, exponent, denominator=1):
    """An integer e such that coefficient * exp(exponent) / denominator <= 2**e."""
    assert coefficient > 0 and denominator > 0
    scaled = Q(exponent) / (LO if exponent >= 0 else HI)
    return (coefficient.bit_length() - (denominator.bit_length() - 1)
            - ((-scaled.numerator) // scaled.denominator))


def lower_exceptions():
    # Covers with two large sides, at least one nonsingleton small side,
    # or fewer than D distinct signed demands.
    assert N > D + J and 1 < J < D and N > R
    yield "large rectangle", (2*R*N.bit_length() - R**2)
    for many in (False, True):
        j = J if many else 1
        cap = D*R if many else D + (J-1)*R
        descriptions = (D+1) * 4**D * N**(D+j)
        mean = (N-D-j) * U * Q(3, 2)**j
        # Pr(X <= cap) <= 16**cap * E[16**(-X)].
        yield ("many doubles" if many else "few doubles"), (
            4*cap + exp2_upper(descriptions, -Q(15, 16)*mean))
    yield "fewer signed demands", exp2_upper(D*(2*N)**D, -(N-D)*2*U)

    # Absence of a private point or a required edge to a private point.
    yield "private supply", exp2_upper(
        comb(2*N, D)*D*(N+1), -(N-D)*Q(3, 2)*U)

    # A basic separator leaves at most one row not paired with a column.
    assert 2*D*D <= N-D+1
    count = comb(N, D) + 2*N*comb(N, D-1)
    yield "at most one unpaired row", exp2_upper(count, -(N-D)*U)


def upper_exceptions(basic):
    k = D + int(basic)
    m = N*comb(N-1, k-1) if basic else comb(2*N, k)
    u = Q(1, 1 << k)
    c = N*u
    err = 4*k*u + 2*c*u/(1-u)
    assert 1 < CUT < k and N > 2*k
    neighbours = sum(comb(k, j)*comb(2*N-k, j) for j in range(1, CUT))
    far = c / (1 << CUT) + err
    assert 0 < far < Q(1, 2)

    # Chebyshev at half the mean. The far term uses exp(t)-1 <= 2t.
    yield "diagonal", 2 + exp2_upper(1, c + err, m)
    yield "near pairs", 2 + exp2_upper(neighbours, c/2 + err, m)
    yield "far pairs", exp2_upper(8*far.numerator, 0, far.denominator)

    # Markov for the discarded sets, conditional on no external candidate.
    bad = k*2*u
    if basic:
        bad += (k-1)*Q(3, 4)**(k-2)
    yield "internal checks", exp2_upper(2*bad.numerator, 0, bad.denominator)


def main():
    total = Q(0)
    for label, rows in (("lower", lower_exceptions()),
                        ("U", upper_exceptions(False)),
                        ("K", upper_exceptions(True))):
        for desc, exponent in rows:
            print(f"{label} {desc}: at most 2^({exponent})")
            total += Q(2)**exponent
    assert total < Q(2)**-55
    print("n=47105*2^256, p=1/2, D_U=O_U=256 and D_K=257: error < 2^(-55)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    main()
