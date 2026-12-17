"""Exact independent checks of the fair counts, projections and bit frame."""
from itertools import product


def partitions(n):
    """Return one labelling of each partition, ordered by first occurrence."""
    labels = [(0,)]
    for _ in range(1, n):
        labels = [p + (i,) for p in labels for i in range(max(p) + 2)]
    for p in labels:
        k = max(p) + 1
        yield p, tuple(p.index(i) for i in range(k))


def check(n):
    vertices = range(n)
    sets = range(1, 1 << n)
    total = 1 << (n * n)
    restricted = [[0] * n for _ in vertices]
    missed = [[0] * n for _ in vertices]
    no_external = [0] * (1 << n)
    bad = [0] * (n + 1)
    noncentral = [0] * (n + 1)
    universal = 0
    full = (1 << n) - 1
    # Project successor sets to blocks for each possible labelling.
    projections = []
    for p, reps in partitions(n):
        masks = [0]  # empty successor set
        for s in sets:
            masks.append(masks[s & (s - 1)] | (1 << p[(s & -s).bit_length() - 1]))
        projections.append((p, reps, masks))

    for word in range(total):
        rows = [(word >> (n * x)) & full for x in vertices]
        cols = [sum(((row >> y) & 1) << x for x, row in enumerate(rows))
                for y in vertices]
        ok = True
        for x in vertices:
            for y in vertices:
                middle = rows[x] & cols[y]
                restricted[x][y] += (middle & ~(1 << x)) == 0
                missed[x][y] += middle == 0
                ok &= bool(middle)
        universal += ok

        mutual = [rows[x] & cols[x] for x in vertices]
        witnesses = [full]
        failed = [False] * (n + 1)
        for s in sets:
            z = witnesses[s & (s - 1)] & mutual[(s & -s).bit_length() - 1]
            witnesses.append(z)
            no_external[s] += (z & ~s) == 0
            failed[s.bit_count()] |= not z
        assert all(not failed[k] or failed[k + 1] for k in range(1, n))
        for k in range(1, n + 1):
            bad[k] += failed[k]

        # A partition gives a bounded morphism precisely when each block
        # has a well-defined set of successor blocks.
        found = [False] * (n + 1)
        for p, reps, masks in projections:
            k = len(reps)
            target = [masks[rows[x]] for x in reps]
            if any(masks[rows[x]] != target[p[x]] for x in vertices):
                continue
            centre = any(row == (1 << k) - 1 and all(t & (1 << i) for t in target)
                         for i, row in enumerate(target))
            if not centre:
                assert not witnesses[sum(1 << x for x in reps)] and failed[k]
                found[k] = True
        for k in range(1, n + 1):
            noncentral[k] += any(found[1:k + 1])

    for x, y in product(vertices, repeat=2):
        assert restricted[x][y] * 4**(n - 1) == total * 3**(n - 1)
        if x == y:
            assert 2 * missed[x][y] == restricted[x][y]
        else:
            # The direct edge is absent, or present with both loops absent.
            assert missed[x][y] * 8 * 4**(n - 2) == 5 * total * 3**(n - 2)
    assert (total - universal) * 4**(n - 1) <= n**2 * 3**(n - 1) * total
    if n == 4:
        assert universal == 6003
    for s in sets:
        k = s.bit_count()
        d = 4**k
        assert no_external[s] * d**(n - k) == (d - 1)**(n - k) * total
        assert noncentral[k] <= bad[k]
        assert bad[k] * d**(n - k) <= n**k * (d - 1)**(n - k) * total
    print(f"n={n} total={total} two-step={universal} "
          f"common failures={bad[1:]} noncentral image up to k={noncentral[1:]}")


def edge(x, y):
    bit = 2*x + 1 if x < y else 2*y + 2 if y < x else 0
    return (max(x, y) >> bit) & 1


def check_extensions():
    patterns = 0
    for n in range(7):
        for bits in product(range(2), repeat=2*n + 1):
            z = (1 << len(bits)) + sum(b << i for i, b in enumerate(bits))
            assert z >= n and edge(z, z) == bits[0]
            for x in range(n):
                assert edge(x, z) == bits[2*x + 1] and edge(z, x) == bits[2*x + 2]
            patterns += 1
    print(f"Bit-frame extension patterns checked={patterns}")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    for size in range(1, 5):
        check(size)
    check_extensions()
