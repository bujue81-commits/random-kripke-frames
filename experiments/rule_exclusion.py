"""Audit the necessary three-letter test without the Lean bit masks."""
from collections import Counter
from itertools import permutations
from math import comb
from pathlib import Path
import re

from profile_rules import avoiding, permute, reduce_family, representatives, union

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "experiments" / "results"
FULL = (1 << 64) - 1
PAIR = 0x0F1B1D89025B301E


def rows(rule):
    return {(m, h) for m in range(8) for h in range(8) if rule >> (8*m+h) & 1}


def encode(table):
    return sum(1 << (8*m+h) for m, h in table)


def surviving(rule, fixed=False, allow_pair=True):
    """Return the non-excluded total/centre choices and their remaining rows."""
    table = rows(rule)
    for k, u in sorted(table):
        if k & ~u:
            continue
        live = {(m, h) for m, h in table if not ((m | h) & ~u or k & ~h)}
        # Four sweeps in Lean. Independently try simultaneous deletion to a fixed point.
        if fixed:
            while True:
                hits = {t for t in range(8) if t == union(m for m, _ in live if m & ~t == 0)}
                smaller = {(m, h) for m, h in live if h in hits}
                if live == smaller:
                    break
                live = smaller
        else:
            for t in list(range(1, 8))*4:
                if t != union(m for m, _ in live if m & ~t == 0):
                    live = {(m, h) for m, h in live if h != t}
        if (k, u) not in live:
            continue
        if any(all(bool(m & i) != bool(h & i) for m, h in live) for i in (1, 2, 4)):
            continue
        if allow_pair and u & 3 == 3 and all(
                not (m & 1 and (m | h) & 2) and not (m & 2 and (m | h) & 1) and
                (m & 3 or bool(h & 1) == bool(h & 2)) for m, h in live):
            continue
        yield u, k, encode(live)


def cross_count(n, a, b, z):
    """Count graphs together with ordered pairs of the given sizes and overlap."""
    pairs = comb(n, a) * comb(a, z) * comb(n-a, b-z)
    outside = n-a-b+z
    free_bits = n*n - (2*a*b-z*z) - outside*(a+b-z)
    choices = (1 << (a+b-z)) - (1 << (a-z)) - (1 << (b-z)) + 1
    return pairs * (1 << free_bits) * choices**outside


def audit_cross():
    """Check all intersections and loops by independent graph enumeration."""
    for n in range(1, 4):
        count = Counter()
        top = 1 << n
        pairs = [(a, b) for a in range(1, top) for b in range(1, top)]
        for graph in range(1 << (n*n)):
            succ = [(graph >> (i*n)) & (top-1) for i in range(n)]
            for a, b in pairs:
                if all(not (a >> i & 1 and row & b) and not (b >> i & 1 and row & a)
                       and ((a | b) >> i & 1 or (row & a and row & b))
                       for i, row in enumerate(succ)):
                    count[a.bit_count(), b.bit_count(), (a & b).bit_count()] += 1
        keys = {(a.bit_count(), b.bit_count(), (a & b).bit_count()) for a, b in pairs}
        assert count == {key: cross_count(n, *key) for key in keys}
    print("Checked the overlap count on every graph and ordered nonempty pair through n=3.")


def audit():
    residual = (RESULTS / "three_letter_residual.txt").read_text(encoding="utf-8").splitlines()
    flags = {int(c, 16): (x, y) for c, _, x, y in (s.split() for s in residual[1:])}
    assert len(flags) == 900
    excluded = {r for r in flags if not list(surviving(r))}
    assert excluded == {r for r in flags if not list(surviving(r, fixed=True))}
    weaker = {r for r in flags if not list(surviving(r, allow_pair=False))}
    assert weaker < excluded and len(weaker) == 175 and PAIR in excluded - weaker
    src = (ROOT / "RandomKripke" / "ExcludedThree.lean").read_text(encoding="utf-8")
    codes = [int(x, 16) for x in re.findall(r"0x[0-9a-f]{16}", src)]
    assert sorted(excluded) == codes == representatives(excluded) and len(codes) == 179
    last = {r for r, f in flags.items() if f == ("0", "0")}
    shadow = (RESULTS / "three_letter_shadows.txt").read_text(encoding="utf-8").splitlines()
    positive = {int(c, 16) for c, masks, _ in (s.split() for s in shadow[1:]) if masks != "-"}
    assert len(last) == 188 and excluded <= last and not positive & excluded
    assert len(positive) == 702 and len(last & positive) == 1
    print("Reproduced all 179 Lean codes among 900 representatives, 175 without the pair test.")
    expanded = {permute(r, 3, order) for r in excluded for order in permutations(range(3))}
    # Complementation exchanges the union of down-sets with a union of up-sets.
    minima = reduce_family(FULL ^ r for r in expanded)
    count = (1 << 64) - avoiding(minima, 64)
    assert len(minima) == len(expanded) == 1061 and count == 7831363411776
    print(f"{len(expanded)} labelled maxima after letter permutations, {count:,} subrules in union.")
    pending = sorted(last - positive - excluded)
    assert len(pending) == 8
    print("Remaining representatives in the last group and their pruned rules:")
    src = (ROOT / "RandomKripke" / "PrunedThree.lean").read_text(encoding="utf-8")
    reductions = [(int(r, 16), int(t, 16))
                  for r, t in re.findall(r"\(0x([0-9a-f]{16}),0x([0-9a-f]{16})\)", src)]
    assert [r for r, _ in reductions] == pending and len({t for _, t in reductions}) == 5
    for r, target in reductions:
        (u, k, table), = surviving(r)
        assert table == target and table & ~r == 0
        assert u == 7 and list(surviving(r, fixed=True)) == [(u, k, table)]
        print(f"{r:016x}  U={u}  K={k}  {table:016x}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    audit()
    audit_cross()
