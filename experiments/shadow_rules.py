"""Finite checks of the directed omission construction and the eight-point quotient."""
from itertools import permutations, product
from pathlib import Path

from profile_rules import permute, union

RESULTS = Path(__file__).with_name("results")
RULE = 0x081D1B8F00513198
SUPPORT = 0x0800008000402080
CORE = (6, 5, 4)


def sparse(omit):
    """Induced counts include missing loops and both ordered directions."""
    return all(sum((e & mask).bit_count() for i, e in enumerate(omit) if mask >> i & 1)
               < 2*mask.bit_count() for mask in range(1, 1 << len(omit)))


def shadow_graph(omit):
    """Order: core, outgoing omissions, incoming omissions, full vertex."""
    m = len(omit)
    top = (1 << (3*m+1)) - 1
    return ([top ^ row ^ (1 << (2*m+i)) for i, row in enumerate(omit)]
            + [top ^ (1 << i) for i in range(m)] + [top]*(m+1))


def hits(row, labels):
    return union(v for j, v in enumerate(labels) if row >> j & 1)


def support(graph, labels):
    return union(1 << (8*x + hits(row, labels)) for row, x in zip(graph, labels, strict=True))


def eight():
    assert sparse(CORE)
    graph = shadow_graph(CORE)
    target = [249, 250, 123, 255, 254, 253, 251, 255]
    f = [0, 1, 2, 4, 5, 6, 3, 3, 7, 3]
    assert set(f) == set(range(8))
    assert all(hits(row, [1 << j for j in f]) == target[f[i]] for i, row in enumerate(graph))
    labels = [1, 2, 7, 0, 0, 0, 0, 4]
    assert support(target, labels) == support(graph, [labels[i] for i in f]) == SUPPORT
    assert RULE.bit_count() == 23 and SUPPORT.bit_count() == 5 and not SUPPORT & ~RULE
    print("Checked the 10-to-8 bounded morphism, five-row support and 23-row rule.")


def overlap():
    tested = 0
    for a in range(1, 13):
        for k in product(range(a+1), repeat=3):
            x, y, z = k
            shared = 2*x*y + x*z + y*z + z*z
            layers = sum(sum(k[i] > t and k[j] > t for i in range(3)
                             for j in range(3) if CORE[i] >> j & 1) for t in range(a))
            assert shared <= a*layers and 3*layers <= 5*sum(k)
            tested += 1
    print(f"Checked the overlap inequality on {tested} agreement vectors.")


def residual():
    lines = (RESULTS / "three_letter_residual.txt").read_text().splitlines()
    rows = [line.split() for line in lines[1:]]
    assert len(rows) == 900
    unseen = {int(x, 16) for x, _, two, small in rows if two == small == '0'}
    assert len(unseen) == 188 and min(unseen, key=int.bit_count) == RULE
    orbit = {permute(SUPPORT, 3, order) for order in permutations(range(3))}
    found = {x for x in unseen if any(not y & ~x for y in orbit)}
    assert found == {RULE}
    print("The five-row certificate covers the 23-row orbit among the 188 listed cases.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    eight()
    overlap()
    residual()
