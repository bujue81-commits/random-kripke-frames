"""Check the optional rows of the reserve construction. Finite checks only."""
from collections import Counter
from functools import reduce
from itertools import combinations
from math import comb
from operator import or_

from reserve_support import CORE, MARK, support, target


def columns(bits, offset, width):
    return frozenset(offset+i for i in range(width) if bits >> i & 1)


def critical_target(d, r, bit, copies):
    """One prescribed mark bit on the r exceptional rows. All see each other."""
    size = 1 << r
    assert 1 <= d <= size and r >= 1 and bit in (0, MARK) and copies >= 1
    mark = 2*size
    first = mark+1+r
    pieces = frozenset(range(mark))
    a = frozenset(range(size))
    e = pieces - a
    w = frozenset(range(mark+1, first))
    labels = [CORE]*size + [4 << (i % d) for i in range(size)] + [MARK] + [0]*r
    edges = [e | columns(i, mark+1, r) for i in range(size)] * 2
    edges.append(e | w)
    edges.extend([a | w | ({mark} if bit else set())] * r)
    # The E piece with index zero is heavier than each other piece.
    for count in range(size+1):
        for omitted in combinations(range(mark), count):
            if count == size and (size in omitted or a.issubset(omitted)):
                continue
            for code in range(2*size):
                seen = (pieces - set(omitted)) | columns(code, mark, 1+r)
                edges.extend([seen] * copies)
                labels.extend([0] * copies)
    return labels, edges


def verify_rows(d, allowed, labels, edges, copies, lower):
    assert len(labels) == len(edges)
    assert all(0 <= v < len(labels) for row in edges for v in row)
    rows = Counter((mask, reduce(or_, (labels[v] for v in row), 0))
                   for mask, row in zip(labels, edges, strict=True))
    expected = support(d) - {(0, CORE | u) for u in (0, MARK) if u not in allowed}
    assert rows.keys() == expected
    for (own, hits), count in rows.items():
        if own == MARK:
            assert count == 1
        elif own:
            assert count >= lower
        elif hits & ~(CORE | MARK):
            assert count >= copies
        else:
            assert count == allowed[hits & MARK]


def check_critical(d, r, bit, copies):
    labels, edges = critical_target(d, r, bit, copies)
    size = 1 << r
    first = 2*size + 1 + r
    verify_rows(d, {bit: r}, labels, edges, copies, size//d)
    # Independent integer sizes exhibiting the strict cut for mixed lists.
    # The core has total k-1 and the reserve k+log2(k).
    k = 2**16
    weights = [k//size]*size + [k//size-256]*size
    weights[0] -= 1
    weights[size] += 256*size+16
    assert sum(weights[:size]) == k-1 and sum(weights[size:]) == k+16
    bulk = Counter(edges[first:])
    assert set(bulk.values()) == {copies}
    for mask in range(1 << first):
        seen = columns(mask, 0, first)
        weight = sum(w for i, w in enumerate(weights) if i not in seen)
        both = any(i in seen for i in range(size)) and any(i in seen for i in range(size, 2*size))
        assert (seen in bulk) == (both and weight < k)
    assert frozenset(range(first)) in bulk
    return len(edges)


def check_counts(n, k):
    """Fix S=[k] with mark zero. Count E, W and hits on the mark within W."""
    hist = Counter()
    mask = (1 << k)-1
    for code in range(1 << (n*n)):
        rows = [(code >> (i*n)) & ((1 << n)-1) for i in range(n)]
        if any(row & mask for row in rows[:k]) or any(row & mask == 1 for row in rows[k:]):
            continue
        e = sum(1 << i for i in range(k, n) if not rows[i] & mask)
        w = [row for row in rows[k:] if row & mask and not row & e]
        hist[e.bit_count(), len(w), sum(row & 1 for row in w)] += 1
    expected = Counter()
    for t in range(n-k+1):
        v = n-k-t
        base = comb(n-k, t) * (2**(k-1)-1)**v * 2**(v*n+t*(k+t))
        for r in range(v+1):
            count = base * comb(v, r) * (2*(2**t-1))**(v-r)
            for hits in range(r+1):
                expected[t, r, hits] = count * comb(r, hits)
    assert hist == expected


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    for n in range(2, 5):
        for k in range(2, n+1):
            check_counts(n, k)
    print("Exact blank, exceptional and mark-hit counts passed through order four.")
    for size in range(1, 7):
        for d in range(1, size+1):
            if size % d == 0:
                for b in range(1, 4):
                    labels, edges = target(d, size, b, upper=True)
                    verify_rows(d, {}, labels, edges, b, size//d)
    assert len(target(1, 1, 1, upper=True)[0]) == 5
    sizes = [check_critical(d, r, bit, b) for r in (1, 2) for d in range(1, 2**r+1)
             for bit in (0, MARK) for b in (1, 2, 3)]
    assert min(sizes) == 34
    print(f"Checked 42 upper-tail and {len(sizes)} critical targets, including both 34-point cases.")
