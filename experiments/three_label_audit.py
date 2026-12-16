"""Finite audits for three-label bounds and the four marked-row targets."""
from fractions import Fraction as Q
from itertools import permutations, product

from five_point_census import canonical, census, forced_patterns, three_label_balance


# The 27 open codes immediately before the three-label and loop tests.
BEFORE = set("""
0001010111010111 0001101110110111 0011010100111011 0011010101010111
0011010101111011 0011010111010111 0011011100111011 0011100101111011
0011101100110111 0011101100111011 0011101101111011 0011110100111011
0011110100111101 0011110101111011 0011110101111101 0011110111010111
0011111100111101 0011111101101111 0111010100111011 0111010101111011
0111010101111101 0111010110111101 0111010111010111 0111010111101111
0111011110101111 1001111011111011 1011011101111101
""".split())


def matrix(code):
    return [[1]*5] + [[1, *map(int, code[i:i+4])] for i in range(0, 16, 4)]


def generate():
    # Generate all free completions of the required four zeroes and two ones.
    hits = {}
    for a, b, c, d in permutations(range(4)):
        for ab, ac in product(((a, b), (b, a)), ((a, c), (c, a))):
            base = ['?']*16
            for i, j in ((a, a), (b, c), ab, ac):
                base[4*i+j] = '0'
            base[4*d+a] = base[4*d+c] = '1'
            free = [i for i, val in enumerate(base) if val == '?']
            for bits in product('01', repeat=len(free)):
                for index, bit in zip(free, bits):
                    base[index] = bit
                hits.setdefault(''.join(base), set()).add(base[4*c+b])
    return hits


def check_rectangles():
    for b, m in product(range(1, 4), repeat=2):
        # B to C must be empty. Enumerate all possible reverse rows.
        for r in (Q(1, 2), Q(1, 3), Q(1, 5)):
            masses = [Q(0), Q(0)]
            for rows in product(range(1 << b), repeat=m):
                present = sum(x.bit_count() for x in rows)
                mass = r**(2*b*m-present)*(1-r)**present
                if not any(rows):
                    masses[0] += mass
                if all(rows):
                    masses[1] += mass
            assert masses == [r**(2*b*m), (r**b*(1-r**b))**m]
            assert max(masses) <= (r*(1-r)*Q(3, 4)**(b-1))**m


def check_multiple_preimages():
    # Three disjoint groups: k A rows, b B rows and one outside row.
    # Count all restrictions to A and B columns without imposing B-to-B.
    for k, b in product((1, 2), (2, 3)):
        a_mask = (1 << k)-1
        rows = range(1 << (k+b))
        a_ok = sum(row == 0 for row in rows)
        b_ok = sum(not row & a_mask for row in rows)
        outside_ok = sum(bool(row & a_mask) or row == 0 for row in rows)
        mass = Q(a_ok**k*b_ok**b*outside_ok, len(rows)**(k+b+1))
        q = Q(1, 2**k)
        assert mass == q**(k+2*b)*(1-q*(1-Q(1, 2**b)))


def check_marks():
    expected = ('0011001100110111', '0011011100111011',
                '0011101100111011', '0011111100111011')
    for i, j in product(range(2), repeat=2):
        code = canonical(matrix(f'0011{i}{j}1100111011'))
        assert code == expected[2*i+j]
        if i:
            assert forced_patterns()[code] == 'marked row one'
    for s in range(2, 5):
        # Exact internal patterns for the two oscillating witnesses.
        for x, y, j, k in product(range(s), range(s), range(2), range(2)):
            first = j << (x*s+x)
            second = k << (y*s+y)
            assert (first == second) == (j == k and (not j or x == y))
    return set(expected[1:3])


if __name__ == '__main__':
    check_rectangles()
    check_multiple_preimages()
    new_marks = check_marks()
    hits = generate()
    for n in range(65536):
        key = format(n, '016b')
        assert three_label_balance(matrix(key)) == (key in hits), key
    new_zero = BEFORE.intersection(hits)
    assert len(new_zero) == 12
    for bit in '01':
        codes = sorted(key for key in new_zero if hits[key] == {bit})
        assert len(codes) == 6
        print('C to B =', bit, codes)
    classified = {}
    counts, pending = census(classified)
    assert counts['balance zero'] == 12 and counts['oscillates'] >= 2
    assert all(classified[key] == 'balance zero' for key in new_zero)
    assert classified['0011011100111011'] == 'oscillates'
    assert classified['0011101100111011'] == 'marked row one'
    assert set(pending) <= BEFORE-new_zero-new_marks
    print('Verified all 65536 matrices and the 14 newly classified codes.')
