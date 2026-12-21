"""Compare the overlap exclusion with the earlier representative list."""
from itertools import permutations
import re

from rule_exclusion import FULL, RESULTS, ROOT, avoiding, permute, reduce_family, surviving


def exclusion_lists():
    src = ROOT / "RandomKripke"
    previous = (src / "ExcludedThree.lean").read_text(encoding="utf-8")
    old = {int(x, 16) for x in re.findall(r"0x[0-9a-f]{16}", previous)}
    extra = (src / "CrossExclusion.lean").read_text(encoding="utf-8").split("def excludedWithCross")[0]
    added = {int(x, 16) for x in re.findall(r"0x[0-9a-f]{16}", extra)}
    return old, added


def audit():
    old, added = exclusion_lists()
    residual = (RESULTS / "three_letter_residual.txt").read_text(encoding="utf-8").splitlines()
    last = {int(c, 16) for c, _, x, y in (s.split() for s in residual[1:]) if x == y == "0"}
    target = 0x1010108010503000
    assert added == {r for r in last if list(surviving(r)) == [(7, 4, target)]}
    codes = old | added
    assert len(added) == 4 and codes < last and len(codes) == 183
    expanded = {permute(r, 3, order) for r in codes for order in permutations(range(3))}
    minima = reduce_family(FULL ^ r for r in expanded)
    count = (1 << 64) - avoiding(minima, 64)
    assert len(expanded) == len(minima) == 1085 and count == 7836185812800
    print(f"{len(codes)} excluded representatives, {len(expanded)} labelled maxima, "
          f"{count:,} distinct subrules.")
    pending = sorted(last - codes - {0x081D1B8F00513198})
    assert len(pending) == 4
    for r in pending:
        (_, _, t), = surviving(r)
        print(f"{r:016x} reduces to {t:016x}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    audit()
