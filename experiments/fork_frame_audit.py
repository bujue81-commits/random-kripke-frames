"""Independent finite checks of the one-letter obstruction and a second proof route.

Only the Lean development uses the infinite incoming ray. Here we also
enumerate all bounded-morphism kernels on small centred directed cycles.
"""
from math import factorial, gcd


def evaluate(rows, red):
    mask = (1 << len(rows))-1

    def diamond(s):
        return sum(1 << i for i, row in enumerate(rows) if row & s)

    sees = diamond(red)
    c = mask & ~red & ~sees
    d = mask & ~red & sees & ~diamond(c)
    # The formula says that some point sees another in its own named set.
    bad = (red & sees) | (c & diamond(c)) | (d & diamond(d))
    return bad, diamond(diamond(bad)), (red, c, d)


def stable_box(rows, cones, mask):
    # Evaluate the basic formula on every valuation, independently of
    # the structural test for closed two-step components below.
    for red in range(mask+1):
        q = sum(1 << x for x, cone in enumerate(cones) if not cone & ~red)
        if q & ~red or accumulate(rows, q) & ~q or accumulate(rows, mask ^ q) & q:
            return False
    return True


def check_all(n):
    mask = (1 << n)-1
    failures = local_failures = two_step = multipart = 0
    for word in range(1 << (n*n)):
        rows = [(word >> (n*x)) & mask for x in range(n)]
        cones = [accumulate(rows, row) for row in rows]
        universal = all(cone == mask for cone in cones)
        two_step += universal
        closed = all(cone >> x & 1 and not accumulate(rows, cone) & ~cone
                     and all(cones[y] == cone for y in range(n) if cone >> y & 1)
                     for x, cone in enumerate(cones))
        assert stable_box(rows, cones, mask) == closed
        multipart += closed and not universal
        fails = local = False
        for red in range(1 << n):
            bad, reached, sets = evaluate(rows, red)
            if universal:
                assert bool(bad) == (reached == mask)
            if closed and not universal:
                assert reached == sum(1 << x for x, cone in enumerate(cones) if bad & cone)
            local |= reached != mask
            if bad:
                continue
            fails = True
            a, c, d = sets
            assert not (a & c or a & d or c & d)
            for x, row in enumerate(rows):
                if a >> x & 1:
                    assert not row & a
                elif c >> x & 1:
                    assert not row & (a | c)
                elif d >> x & 1:
                    assert not row & d
                else:
                    assert row & a and row & c
        failures += fails
        local_failures += local
    print(f"n={n}: {failures} universal and {local_failures} basic failures, "
          f"checked agreement on {two_step} two-step frames and "
          f"local evaluation on {multipart} disconnected stable frames")


def accumulate(rows, selected):
    result = 0
    for i, row in enumerate(rows):
        if selected >> i & 1:
            result |= row
    return result


def cycle_rows(r):
    hub = 1 << r
    return [hub | (1 << ((i+1) % r)) for i in range(r)] + [2*hub-1]


def partitions(n, labels=(0,)):
    if len(labels) == n:
        yield labels
        return
    for a in range(max(labels)+2):
        yield from partitions(n, labels+(a,))


def quotient(rows, labels):
    q = [None] * (max(labels)+1)
    for row, label in zip(rows, labels, strict=True):
        successors = frozenset(labels[y] for y in range(len(rows)) if row >> y & 1)
        if q[label] is not None and q[label] != successors:
            return None
        q[label] = successors
    return q


def check_cycles():
    for r in range(3, 100, 2):
        red = sum(1 << i for i in range(2, r, 2))
        bad, reached, (a, c, d) = evaluate(cycle_rows(r), red)
        assert (bad, reached, a, c, d) == (0, 0, red, 1, (1 << r)-2-red)
    total = 0
    for r in range(2, 10):
        rows = cycle_rows(r)
        images = set()
        for labels in partitions(r+1):
            total += 1
            q = quotient(rows, labels)
            if q is not None:
                complete = all(len(row) == len(q) for row in q)
                images.add((len(q), complete))
        expected = {(1, True), (2, True)}
        if r % 2 == 0:
            expected.add((2, False))
        expected.update((d+1, False) for d in range(2, r+1) if r % d == 0)
        assert images == expected, (r, images, expected)
    for bound in range(101):
        r = 2*factorial(bound)+1
        assert r > bound and r >= 3 and r % 2
        assert all((r-1) % d == 0 and gcd(d, r) == 1 for d in range(1, bound+1))
    print(f"Checked {total} partitions, 49 odd-cycle valuations and 101 length choices")


def check_ray_prefix():
    # A finite cut keeps all rows pointing towards the fork. Such a cut
    # need not share the finite-quotient property of the infinite frame.
    for size in range(1, 101):
        n = size + 4
        rows = [(1 << n)-1, 1 | 4, 1 | 8, 1 | 2, 1 | 2 | 4]
        rows += [1 | (1 << (x-1)) for x in range(5, n)]
        red = 8 | sum(1 << x for x in range(4, n, 2))
        bad, reached, (a, c, d) = evaluate(rows, red)
        assert (bad, reached, c, a | c | d) == (0, 0, 2, (1 << n)-2)
    print("Checked 100 finite incoming-ray truncations")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    for size in range(1, 5):
        check_all(size)
    check_cycles()
    check_ray_prefix()
