"""Finite checks for OVERLAPPING_RESERVES.md. No asymptotic conclusions."""
from fractions import Fraction
from itertools import combinations, product


def supports():
    # Reserve hits are numbered 0,C,D,CD. In a set of rows, bit i means
    # that hit i occurs. Exterior bit 2*i+u specifies the mark bit u.
    accepted = set()
    total = 0
    for a, p, y, mark, ext in product(range(1, 16), range(1, 16), range(8, 16),
                                     range(4), range(256)):
        total += 1
        common = mark & 1  # the intersection sees C alone
        for i in range(4):
            if (a | p | y) >> i & 1:
                common &= i
        if not common or not a & p & 8:
            continue
        if ext & 204 == 204:  # both bits at C and CD
            accepted.add((a, p, y, mark, ext))
    generated = {(a, p, y, mark, 204 + empty + 16*other)
                 for a, p, y, mark, empty, other in
                 product((8, 10), (8, 10), (8, 10), (1, 3), range(4), range(4))}
    assert total == 1843200 and accepted == generated and len(accepted) == 256
    print(f"Intersection partial, second exclusive membership full: {len(accepted)}/{total}.")


def ratio(q, j, a, b):
    """Joint probability divided by the product for one source.

    None leaves the word free. 0 requires a blank, 1 requires a hit.
    """
    if a is None or b is None:
        return 1
    if a == b == 0:
        return 1 << j
    if a == b == 1:
        return 1 + Fraction((1 << j)-1, (q-1)**2)
    return Fraction(q-(1 << j), q-1)


def rows():
    count = 0
    for r in range(1, 6):
        for j in range(r+1):
            left = (1 << r)-1
            right = left << (r-j)
            words = range(1 << (2*r-j))
            for a, b in product((None, 0, 1), repeat=2):
                first = {v for v in words if a is None or bool(v & left) == a}
                second = {v for v in words if b is None or bool(v & right) == b}
                assert len(first & second)*len(words) == len(first)*len(second)*ratio(1 << r, j, a, b)
                count += 1
    print(f"Checked {count} pairs of word requirements.")


def moments():
    """Use three blank-set columns, one core source and a mark.

    T has two columns. Its first point is in Y, the other is in Z.
    The sample excludes the exterior list tests, which use other columns
    or exterior sources.
    """
    for core, exclusive, blank_mark in product((False, True), repeat=3):
        choices = []
        for y, z in combinations(range(3), 2):
            other = 3-y-z
            req = [None]*5
            req[z] = 0
            if exclusive:
                req[other] = 1
            if core:
                req[3] = 1
            if blank_mark:
                req[4] = 0
            choices.append(((1 << y) | (1 << z), req))
        single = Fraction(1, 4)**(1+blank_mark)*Fraction(3, 4)**(core+exclusive)
        second = 0
        for (s, a), (t, b) in product(choices, repeat=2):
            pair = single**2
            for u, v in zip(a, b, strict=True):
                pair *= ratio(4, (s & t).bit_count(), u, v)
            second += pair

        first_sum = second_sum = 0
        for words in product(range(8), repeat=5):
            hits = sum(all(flag is None or bool(word & mask) == flag
                           for word, flag in zip(words, req, strict=True))
                       for mask, req in choices)
            first_sum += hits
            second_sum += hits**2
        assert first_sum == 8**5*len(choices)*single
        assert second_sum == 8**5*second
    print("Both moments matched 32768 internal arrays in each of eight cases.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    supports()
    rows()
    moments()
