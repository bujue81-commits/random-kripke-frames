"""Enumerate supports and subrules still needing work under four positive cases.

The probability-one claims for the six-point families are hand proofs.
This script only checks finite tables, witnesses and row deletions.
"""
from itertools import permutations, product

from cross_exclusion import exclusion_lists
from profile_rules import bits, blockers, reduce_family
from rule_exclusion import permute, rows, surviving, union
from six_point_mark import outer_target, target

TABLES = (0x00B5018500F100B0, 0x0001C1A1000000D0, 0x200001A100000090, 0x081D1B8F00513198)
EIGHT = (249, 250, 123, 255, 254, 253, 251, 255)


def supports(rule, graph):
    table = rows(rule)
    full = (1 << len(graph)) - 1
    centre = next(i for i, mask in enumerate(graph)
                  if mask == full and all(r >> i & 1 for r in graph))
    targets = [[i for i in range(len(graph)) if row >> i & 1] for row in graph]
    # A centre hits the union and its own mask occurs in every hit mask.
    for k, u in table:
        if k & ~u:
            continue
        live = [(m, h) for m, h in table if not (m | h) & ~u and not k & ~h]
        choices = [sorted({m for m, h in live if row != full or h == u}) for row in graph]
        choices[centre] = [k]
        for labels in product(*choices):
            if union(labels) != u:
                continue
            code = 0
            for m, dest in zip(labels, targets):
                h = union(labels[i] for i in dest)
                if (m, h) not in table:
                    break
                code |= 1 << (8*m + h)
            else:
                yield code


def exclusions():
    old, added = exclusion_lists()
    codes = old | added
    assert len(codes) == 183
    return {permute(c, 3, order) for c in codes for order in permutations(range(3))}


def audit():
    graphs = [target(*p) for p in product(range(2), repeat=3)]
    graphs += [outer_target(*p) for p in product(range(2), repeat=4)]
    graphs.append(EIGHT)
    excluded = exclusions()
    sizes = []
    total = set()
    for table in TABLES:
        minima = reduce_family(code for graph in graphs for code in supports(table, graph))
        assert minima and all(code & table == code for code in minima)
        assert all(all(code & e != code for e in excluded) for code in minima)
        cuts = blockers(minima)
        pending = set()
        for cut in cuts:
            assert all(code & cut for code in minima)
            assert all(any(code & cut == bit for code in minima) for bit in bits(cut))
            child = table ^ cut
            for _, _, code in surviving(child):
                if any(code & e == code for e in excluded):
                    continue
                if all(list(surviving(permute(code, 3, order))) for order in permutations(range(3))):
                    pending.add(code)
        sizes.append((len(minima), len(cuts), len(pending)))
        total.update(pending)
        print(f"{table:016x}   {len(cuts)} cuts")
        print("  supports", *(f"{x:016x}" for x in sorted(minima)))
        print("  pending ", *(f"{x:016x}" for x in sorted(pending)))
    assert sizes == [(4, 6, 4), (2, 6, 4), (1, 5, 2), (1, 5, 4)]
    assert len(total) == 14


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    audit()
