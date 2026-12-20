"""Count local rules admitting a profile witness, using ProfileRules.lean.

Bit (w*m+h) permits membership m with hit mask h, where w=2**d.
All enumerations and counts here are finite Python checks.
"""
from collections import Counter
from functools import cache
from itertools import permutations, product
from pathlib import Path

from test_assignments_audit import compatible, masks, union


def bits(mask):
    while mask:
        yield mask & -mask
        mask &= mask-1


def reduce_family(family):
    """Keep inclusion-minimal masks, sorted by size."""
    result = []
    for x in sorted(set(family), key=lambda a: (a.bit_count(), a)):
        if not any(y & x == y for y in result):
            result.append(x)
    return tuple(result)


def templates(d):
    """Generate intersection requirements for rules with no diagonal row."""
    w = 1 << d
    for family in range(1, 1 << w, 2):
        u = [i for i in range(w) if family >> i & 1]
        if any(a | b not in u for a in u for b in u):
            continue
        for ell in u:
            for k in range(w):
                if k & ~ell:
                    continue
                rows = [(m, h, 1 << (w*m+h)) for m in u for h in u
                        if k & ~h == 0 and m != h]
                # Supply every bit of each J by a membership contained in J.
                clauses = {sum(b for m, h, b in rows if m & ~j == 0 and m & i)
                           for j in u for i in bits(j)}
                # Labels for new points with no incoming old edges.
                clauses.update(sum(b for m, h, b in rows
                                   if m & ~ell == 0 and ell & ~h == 0 and m & i)
                               for i in bits(ell))
                # Labels safe even if every old point reaches them.
                clauses.update(sum(b for m, h, b in rows if m & ~k == 0 and h == ell | j)
                               for j in u)
                if 0 not in clauses:
                    yield reduce_family(clauses)


def minimal_rules(d):
    w = 1 << d
    # A constant membership satisfies a diagonal row on a complete frame.
    found = [1 << (w*i+i) for i in range(w)]

    def visit(clauses, chosen):
        if any(a & ~chosen == 0 for a in found):
            return
        if not clauses:
            found[:] = [a for a in found if chosen & ~a]
            found.append(chosen)
            return
        for b in bits(clauses[0]):
            visit([c for c in clauses if not c & b], chosen | b)

    for cs in sorted(set(templates(d)), key=lambda t: (sum(c.bit_count() for c in t), t)):
        visit(cs, 0)
    return reduce_family(found)


def avoiding(minima, width):
    """Count assignments containing no minimum. Cache on the active bits only."""
    @cache
    def count(rows):
        if not rows:
            return 1
        if not rows[0]:
            return 0
        active = union(rows).bit_count()
        forced = union(x for x in rows if x.bit_count() == 1)
        if forced:
            rest = tuple(x for x in rows if not x & forced)
            return count(rest) << (active - forced.bit_count() - union(rest).bit_count())
        freqs = Counter(b for x in rows for b in bits(x))
        b = max(freqs, key=freqs.get)
        absent = tuple(x for x in rows if not x & b)
        present = reduce_family(x & ~b for x in rows)
        return sum(count(rest) << (active - 1 - union(rest).bit_count())
                   for rest in (absent, present))

    return count(minima) << (width - union(minima).bit_count())


def permute(rule, d, order):
    w = 1 << d
    masks_by_index = [sum(1 << order[i] for i in range(d) if j >> i & 1) for j in range(w)]
    return sum(1 << (w*masks_by_index[m]+masks_by_index[h])
               for m in range(w) for h in range(w) if rule >> (w*m+h) & 1)


def blockers(minima):
    """Inclusion-minimal sets of forbidden rows meeting every positive minimum."""
    @cache
    def cover(rows):
        if not rows:
            return (0,)
        if not rows[0]:
            return ()
        forced = union(x for x in rows if x.bit_count() == 1)
        if forced:
            rest = tuple(x for x in rows if not x & forced)
            return tuple(x | forced for x in cover(rest))
        freqs = Counter(b for x in rows for b in bits(x))
        b = max(freqs, key=freqs.get)
        # Forbid b, or keep b and meet each requirement elsewhere.
        left = cover(tuple(x for x in rows if not x & b))
        rest = reduce_family(x & ~b for x in rows)
        right = cover(rest)
        # If removing b still meets every requirement, b was redundant.
        return right + tuple(x | b for x in left if not all(x & r for r in rest))

    return tuple(sorted(cover(minima), key=lambda a: (a.bit_count(), a)))


def five_rules(d):
    """Supports of all valuations on the fixed positive image markFive."""
    w = 1 << d
    edges = [26, 26, 26, 27, 31]
    for labels in product(range(w), repeat=5):
        hits = [union(labels[i] for i in range(5) if row >> i & 1) for row in edges]
        yield union(1 << (w*m+h) for m, h in zip(labels, hits, strict=True))


def trace_rule(u, v):
    """Translate the two flags of traceRule into the 64-bit representation."""
    def allowed(m, h):
        return (h & 1 and m & 6 != 6 and not (m & 6 and h & 6)
                and (not h & 4 or h & 2)
                and bool(m & 1) == bool(h & 4 or u and m & 2 or v and m & 4))

    return sum(1 << (8*m+h) for m in range(8) for h in range(8) if allowed(m, h))


def representatives(rules):
    return sorted({min(permute(r, 3, order) for order in permutations(range(3))) for r in rules})


def audit(d):
    w = 1 << d
    minima = minimal_rules(d)
    # Recheck every witness using the exact-support criterion.
    for x in minima:
        rows = {divmod(b.bit_length()-1, w) for b in bits(x)}
        assert {h for _, h in rows} <= masks(rows) and compatible(rows, w-1)
    for order in permutations(range(d)):
        assert {permute(x, d, order) for x in minima} == set(minima)
    if d == 2:
        from local_rules import closure, table
        from log_operands import exact
        allowed = closure([exact(table(i)) for i in range(65536)])
        assert all(ok == any(x & ~i == 0 for x in minima) for i, ok in enumerate(allowed))
    negative = avoiding(minima, w*w)
    assert (len(minima), negative) == {1: (2, 4), 2: (13, 2208),
                                       3: (1695, 747881185722368)}[d]
    dual = blockers(minima)
    full = (1 << (w*w))-1
    maxima = tuple(full ^ x for x in dual)
    assert len(set(maxima)) == len(maxima) == {1: 1, 2: 7, 3: 5128}[d]
    # Each complement must fail every template. Recount with bits reversed.
    for clauses in set(templates(d)):
        assert all(any(not x & c for c in clauses) for x in maxima)
    assert all(not x >> (i*w+i) & 1 for x in maxima for i in range(w))
    assert negative + avoiding(dual, w*w) == full+1
    print(f"{d} letters, {len(minima)} minimal rules, {full+1-negative} with a "
          f"profile witness, {negative} without.")
    if d < 3:
        return
    extra = reduce_family(x for x in set(five_rules(d)) if not any(y & x == y for y in minima))
    covered = [x for x in maxima if any(x & y == y for y in extra)]
    assert set(extra) == {permute(trace_rule(u, v), 3, order)
                          for u, v in product((False, True), repeat=2)
                          for order in permutations(range(3))}
    assert len(extra) == 24 and len(covered) == 333
    assert all(x.bit_count() == 5 for x in extra)
    leftover = avoiding(reduce_family(minima + extra), w*w)
    assert leftover == 746187510800384
    print(f"{len(maxima)} maximal rules without a profile, {len(covered)} realized on markFive.")
    print(f"markFive adds {negative-leftover} rules beyond profiles.")
    pos, neg, more = map(representatives, (minima, maxima, extra))
    assert (len(pos), len(neg), len(representatives(covered))) == (301, 877, 57)
    return (["Minimal rules with a profile witness"] + [f"{x:016x}" for x in pos]
            + ["", "Maximal rules without a profile witness"] + [f"{x:016x}" for x in neg]
            + ["", "Minimal additional supports on markFive"] + [f"{x:016x}" for x in more])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    audit(1)
    audit(2)
    result = Path(__file__).with_name("results") / "three_letter_profiles.txt"
    assert audit(3) == result.read_text(encoding="utf-8").splitlines()
