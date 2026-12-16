"""Rational enclosures for constants in FIVE_POINT_TRANSITION_ZH.md."""
from fractions import Fraction as Q


def log_bounds(x):
    # ln(x) = 2 atanh((x-1)/(x+1)), with a geometric remainder bound.
    assert isinstance(x, Q) and x > 0
    z = (x-1)/(x+1)
    total = 2*sum(z**i/i for i in range(1, 32, 2))
    error = 2*abs(z)**33/(33*(1-z*z))
    return total-error, total+error


def r_bounds(a):
    lo, hi = log_bounds(a)
    return a/(a+1+hi), a/(a+1+lo)


def check():
    a, A = Q('1.52219015'), Q('1.52219016')
    r, R = r_bounds(a)[0], r_bounds(A)[1]
    b, B = a*r, A*R
    assert 2+2*log_bounds(a*r_bounds(a)[1])[1]-a < 0
    assert 2+2*log_bounds(A*r_bounds(A)[0])[0]-A > 0
    assert Q('.4826600672') < 1-R < 1-r < Q('.4826600678')
    assert Q('.787') < b < B < Q('.788')
    high = Q('.5')+Q('1.5')*(1/A-(1-r)/r)
    low = Q('1.5')*(2/A-1)+Q('1.1')*log_bounds(b)[0]/log_bounds(1/R)[0]
    assert high > 0 and low > 0
    assert Q('.78')-1-log_bounds(Q('.78'))[0] < Q('.03')
    assert Q('.46')**2*Q('.78')/Q('.54') > Q('.30')
    assert -log_bounds(Q('.54'))[1]/2 > Q('.30')
    print('p_c enclosure (rounded for display)', float(1-R), float(1-r))
    print('logarithmic margins (rounded)', float(high), float(low))


if __name__ == '__main__':
    check()
