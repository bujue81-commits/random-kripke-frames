"""Check the deterministic refinement criterion on small labelled frames."""
from itertools import product


def refinement_counts(labels, edges):
    """Start at membership. Split each class by the set of classes hit."""
    colours = list(labels)
    counts = [len(set(colours))]
    while True:
        rows = [(own, frozenset(c for j, c in enumerate(colours) if edge >> j & 1))
                for own, edge in zip(colours, edges, strict=True)]
        names = {row: i for i, row in enumerate(dict.fromkeys(rows))}
        if len(names) == counts[-1]:
            return tuple(counts)
        counts.append(len(names))
        colours = [names[row] for row in rows]


def smallest_quotient(labels, edges):
    """Search all onto maps, without using any refinement information."""
    n = len(labels)
    for k in range(n+1):
        for f in product(range(k), repeat=n):
            if len(set(f)) != k:
                continue
            # The target relation is forced by the successor-image equation.
            rows = {(f[i], labels[i], frozenset(f[j] for j in range(n) if e >> j & 1))
                    for i, e in enumerate(edges)}
            if len(rows) == k:
                return k
    raise AssertionError("Missing identity map.")


def audit():
    cases = 0
    for n in range(4):
        for edges in product(range(1 << n), repeat=n):
            for labels in product(range(4), repeat=n):
                counts = refinement_counts(labels, edges)
                minimum = smallest_quotient(labels, edges)
                assert counts[-1] == minimum
                for m in range(n+1):
                    assert (counts[min(m, len(counts)-1)] <= m) == (minimum <= m)
                cases += 1
    assert cases == 33033
    print(f"Refinement and exhaustive quotient search agree on {cases} labelled models.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    audit()
