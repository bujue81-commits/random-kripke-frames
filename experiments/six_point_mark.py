"""Audit the marked six-point family. Limit labels come from a hand proof."""
import argparse
from collections import Counter
from itertools import permutations, product
from pathlib import Path

DATA = Path(__file__).resolve().parent / "results"


def target(barred, loop, incoming):
    # x, D, T0, T1, R0, R1. Both x and D miss D.
    return (60 - (4 << barred) + loop, 60 + incoming, 60, 61, 62, 63)


def outer_target(rare, loop, incoming, selected):
    # x, A, E, T, R0, R1. A misses T. E misses A.
    return (62+loop, 52+incoming, 60+rare, 62+selected, 62, 63)


def canonical(g):
    assert g[5] == 63 and all(row & 32 for row in g)
    return min("".join(str(g[i] >> j & 1) for i in order for j in order)
               for order in permutations(range(5)))


def check_support(g, memberships, code, reduced, original):
    rows = set()
    for m, mask in zip(memberships, g):
        hits = 0
        for j, value in enumerate(memberships):
            if mask >> j & 1:
                hits |= value
        rows.add(8*m + hits)
    support = sum(1 << row for row in rows)
    assert support == code
    for rule in (reduced, original):
        assert support & rule == support


def check_rule():
    g = target(1, 0, 1)
    assert g == (52, 61, 60, 61, 62, 63)
    check_support(g, (5, 7, 0, 4, 0, 0), 0x2000012000000090,
                  0x200001A100000090, 0x6E0E4FEF020A00DE)
    g = outer_target(0, 0, 0, 1)
    assert g == (62, 52, 60, 63, 62, 63)
    check_support(g, (2, 5, 0, 4, 0, 0), 0x00000180002000B0,
                  0x00B5018500F100B0, 0x0ABF0B8F02FB00BA)
    check_support(g, (5, 6, 0, 4, 0, 0), 0x00014080000000D0,
                  0x0001C1A1000000D0, 0x0E0FCFAF020A00DE)


def check_outer():
    # For a fixed exterior vertex, count all incident bits used for labels.
    for k in range(2, 6):
        m = 1 << k
        for r, b in product(range(2), repeat=2):
            counts = Counter()
            for out, inward, xbit in product(range(m), range(m), range(2)):
                if not out:
                    if xbit == r:
                        counts["E"] += 1
                elif xbit == b and not inward:
                    counts["T"] += 1
                else:
                    counts[xbit] += 1
            assert counts == {"E": m, "T": m-1, b: (m-1)**2, 1-b: m*(m-1)}
        for j in range(k+1):
            a = set(range(k))
            d = set(range(k-j, 2*k-j))
            # Include coincidences, cross-membership and two fresh marks.
            universe = set(range(2*k-j+2))
            for x, y in product(universe-a, universe-d):
                first = set(product(a, a | {x})) | {(x, x)}
                second = set(product(d, d | {y})) | {(y, y)}
                collisions = int(x in d) + int(y in a) + int(x == y)
                assert len(first & second) <= j*j + (j+1)*collisions
                assert len(a | d | {x, y}) >= max(k+1, 2*k-j)


def check_exterior():
    # Enumerate the independent row bits and the opposite mark bit.
    for k in range(2, 7):
        for barred in range(2):
            counts = Counter()
            for bits in range(1 << k):
                group = 2*int(bits >= 2) + (bits & 1)
                for edge in range(2):
                    if group != barred or not edge:
                        counts[group] += 1
            expected = [2, 2, (1 << k)-2, (1 << k)-2]
            expected[barred] -= 1
            assert [counts[i] for i in range(4)] == expected
        for j in range(k+1):
            # Two k-sets with first j columns in common. A joint violation
            # prescribes two row masks and at least one reverse edge.
            right = ((1 << j)-1) | (((1 << (k-j))-1) << k)
            left = (1 << k)-1
            for x in range(k):
                for y in range(2*k-j):
                    if not (right >> y & 1):
                        continue
                    for barred in range(2):
                        ways = sum((bits & left) == (barred << x) and
                                   (bits & right) == (barred << y)
                                   for bits in range(1 << (2*k-j)))
                        assert ways <= 1 and ways * 2 <= 1 << len({x, y})


def audit(check):
    check_rule()
    check_outer()
    check_exterior()
    pending = set((DATA / "six_point_after_mutual.txt").read_text().splitlines())
    inside = {canonical(target(*p)): p for p in product(range(2), repeat=3)}
    outside = {canonical(outer_target(*p)): p for p in product(range(2), repeat=4)}
    assert len(inside) == 8 and inside.keys() < pending
    assert len(outside) == 16 and inside.keys().isdisjoint(outside)
    assert {outside[key] for key in outside.keys()-pending} == {
        (1, 1, 0, 0), (1, 1, 0, 1), (1, 0, 1, 0), (1, 1, 1, 0), (1, 1, 1, 1)}
    rest = sorted(pending - inside.keys() - outside.keys())
    assert len(rest) == 315
    rows = ["code,family,bit,loop,incoming,selected,limit"]
    for key in sorted(pending - set(rest)):
        if key in inside:
            b, l, i = inside[key]
            rows.append(f"{key},inside,{b},{l},{i},,one")
        else:
            r, l, i, b = outside[key]
            rows.append(f"{key},outside,{r},{l},{i},{b},one")
    for filename, lines in (("six_point_mark.csv", rows), ("six_point_after_mark.txt", rest)):
        path = DATA / filename
        content = "".join(line + "\n" for line in lines).encode("ascii")
        if check:
            assert path.read_bytes() == content, filename
        else:
            path.write_bytes(content)
    print("Checked 19 new marked targets, exterior bit counts and 3 valuations. "
          "315 remaining under the hand classification.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    audit(parser.parse_args().check)
