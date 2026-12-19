"""Solve reserve-guarded formulas using the hand criterion in RESERVE_MASKS.md.

The output is a table presentation of a countervaluation, not a claim
that the presentation itself is a positive image. The first two tests
are the core and mark. All remaining tests are reserve attributes.
"""
from collections import defaultdict
from functools import reduce
from itertools import combinations
import json
from operator import or_
import sys

from colour_capacity import parse
from palette_capacity import guarded_witness
from phase_separation import evaluate
from reserve_masks import plan, safe_masks, unions


def maximal_tables(d, available):
    """One maximal admissible table per possible reserve membership family."""
    full = (1 << d)-1
    live = full << 2
    a, b = (1, live), (2, live)
    if a not in available or b not in available:
        return
    pool = sorted(m >> 2 for m, h in available if m and not m & 3 and h == live)
    possible = {(h >> 2, (h >> 1) & 1) for m, h in available if not m and h & 1}
    for count in range(1, len(pool)+1):
        for masks in combinations(pool, count):
            if reduce(or_, masks) != full:
                continue
            joins = unions(masks)
            rows = {(i, u) for i, u in possible if i in joins}
            safe = safe_masks(masks, rows)
            if not safe:
                continue
            if reduce(or_, safe) != full:
                rows -= {(0, 0), (0, 1)}
            table = [a, b] + [(m << 2, live) for m in masks]
            table.extend((0, 1 | (u << 1) | (i << 2)) for i, u in sorted(rows))
            yield table, {b: 1}


def presentation(tests, formula, certificate):
    """Recompute all memberships, hits, guard clauses and the failure point."""
    rows = certificate["rows"]
    full = (1 << (len(tests)-2))-1
    live = full << 2
    support = {(m, h) for m, h, _ in rows}
    if support != {tuple(r) for r in certificate["support"]}:
        raise ValueError("The declared support differs from the rows.")
    if (1, live) not in support or sum(m == 2 for m, _, _ in rows) != 1:
        raise ValueError("The core or the unique mark is missing.")
    masks = set()
    exterior = set()
    for m, h in support:
        if m:
            if h != live or (m & 3 and m not in (1, 2)):
                raise ValueError("Invalid active row.")
            if m > 2:
                masks.add(m >> 2)
        elif h & 1:
            exterior.add((h >> 2, (h >> 1) & 1))
        else:
            raise ValueError("An exterior row misses the core.")
    if reduce(or_, masks, 0) != full:
        raise ValueError("Not all reserve tests occur.")
    good = safe_masks(masks, exterior)
    if not good or (any(not i for i, _ in exterior) and reduce(or_, good) != full):
        raise ValueError("The table fails the reserve criterion.")
    return evaluate_rows(tests, formula, certificate)


def evaluate_rows(tests, formula, certificate):
    """Evaluate a presentation after checking its support criterion."""
    rows = certificate["rows"]
    atoms = certificate["atoms"]
    edges = [sum(1 << j for j, (own, _, _) in enumerate(rows) if not own & ~h)
             for _, h, _ in rows]
    val = {a: sum(1 << i for i, (_, _, v) in enumerate(rows) if v[t] == "1")
           for t, a in enumerate(atoms)}
    for j, test in enumerate(tests):
        points = evaluate(parse(test), edges, val)
        hit = sum(1 << i for i, row in enumerate(edges) if row & points)
        if points != sum(1 << i for i, (m, _, _) in enumerate(rows) if m >> j & 1):
            raise ValueError("Membership evaluation failed.")
        if hit != sum(1 << i for i, (_, h, _) in enumerate(rows) if h >> j & 1):
            raise ValueError("Hit evaluation failed.")
    yes = evaluate(parse(formula), edges, val)
    if yes == (1 << len(rows))-1:
        raise ValueError("The formula has no failure point.")
    return next(i for i in range(len(rows)) if not yes >> i & 1)


def witness(tests, formula):
    return search(tests, formula, maximal_tables, presentation)


def search(tests, formula, tables, check):
    if not isinstance(tests, (tuple, list)) or len(tests) < 3:
        raise ValueError("Supply core, mark and at least one reserve test.")
    result = guarded_witness(tests, formula,
                             lambda available: tables(len(tests)-2, available),
                             list, filter_rows=True)
    if result:
        result["failure_point"] = check(tests, formula, result)
        # The first local assignment on a row may be redundant once a
        # global witness uses a different assignment on the same row.
        for row in list(result["rows"]):
            if sum(other[:2] == row[:2] for other in result["rows"]) <= 1:
                continue
            trial = {**result, "rows": result["rows"].copy()}
            trial["rows"].remove(row)
            try:
                trial["failure_point"] = check(tests, formula, trial)
            except ValueError:
                continue
            result = trial
    return result


def expand_witness(tests, formula, certificate, limit=10000):
    """Lift a presentation to the explicit target when its order permits it."""
    presentation(tests, formula, certificate)
    assignments = defaultdict(list)
    for own, hit, vals in certificate["rows"]:
        assignments[own, hit].append(vals)
    masks = {m >> 2 for m, _ in assignments if m > 2}
    exterior = {(h >> 2, (h >> 1) & 1) for m, h in assignments if m == 0}
    copies = max(map(len, assignments.values()))
    base = plan(masks, exterior)
    ordinary_copies = max(len(assignments[0, 1 | (u << 1) | (i << 2)])
                          for i, u in exterior.difference(base.exceptions))
    scheme = plan(masks, exterior, copies, ordinary_copies=ordinary_copies)
    return lift(tests, formula, certificate, assignments, scheme, limit)


def lift(tests, formula, certificate, assignments, scheme, limit):
    """Assign truth vectors by exact row and recheck the expanded frame."""
    labels, edges = scheme.expand(limit)
    active = [(1 << j, m) for j, m in enumerate(labels) if m]
    rows = [(m, reduce(or_, (a for bit, a in active if e & bit), 0))
            for m, e in zip(labels, edges, strict=True)]
    used = defaultdict(int)
    vectors = []
    for row in rows:
        choices = assignments[row]
        vectors.append(choices[used[row] % len(choices)])
        used[row] += 1
    if any(used[row] < len(v) for row, v in assignments.items()):
        raise ValueError("Insufficient copies for an assignment.")
    val = {a: sum(1 << i for i, v in enumerate(vectors) if v[t] == "1")
           for t, a in enumerate(certificate["atoms"])}
    for j, test in enumerate(tests):
        if evaluate(parse(test), edges, val) != sum(
                1 << i for i, own in enumerate(labels) if own >> j & 1):
            raise ValueError("Computed test differs on the expanded target.")
    if evaluate(parse(formula), edges, val) == (1 << len(edges))-1:
        raise ValueError("Failure was lost on the expanded target.")
    return edges, val


def audit():
    from reserve_order import formula as order_formula

    def some(f):
        return ("not", ("U", ("not", f)))

    # Only one mark can be used to witness private valuations.
    tests = ["A", "B", "C"]
    both = ("and", some(("and", "B", "p")), some(("and", "B", ("not", "p"))))
    assert witness(tests, ("not", both)) is None
    assert witness(tests, ("not", some(("and", "B", "p"))))
    assert witness(tests, ("U", ("or", ("not", ("dia", "B")), ("dia", "A")))) is None
    assert witness(["p", "p", "q"], "q") is None
    assert witness(["A", "B", "C", "C"], ("dia", "C"))
    assert witness(["A", "B", ("and", "p", ("dia", "A"))], "p") is None
    assert witness(["A", "B", ("and", "p", ("not", ("dia", "A")))], "p")
    assert witness(["A", "B", ("and", "p", ("U", "s"))], "s") is None
    for bit in (0, 2):
        for r, size in ((1, 34), (2, 1027)):
            f = order_formula(r, bit, basic=False)
            w = witness(tests, f)
            assert w and len(w["rows"]) == 5+r
            edges, val = expand_witness(tests, f, w)
            assert len(edges) == size
            assert evaluate(order_formula(r, bit), edges, val) == 0
    print("Table witnesses lifted to both 34- and 1027-point targets.")
    # Disjoint C,D. Suppressing the singleton D pattern excludes an
    # empty-union witness, but is possible without that witness.
    four = ["A", "B", "C", "D"]
    disjoint = ("U", ("not", ("and", "C", "D")))
    no_d_alone = ("U", ("or", ("not", ("dia", "D")), ("dia", "C")))
    empty = some(("not", ("or", ("dia", "C"), ("dia", "D"))))
    restricted = ("and", disjoint, no_d_alone)
    assert witness(four, ("not", ("and", restricted, empty))) is None
    assert witness(four, ("not", restricted))
    # Overlap can restore coverage with only the joint membership.
    assert witness(four, ("not", ("and", no_d_alone, empty)))
    try:
        witness(tests, ("dia", "unlisted"))
    except ValueError:
        pass
    else:
        raise AssertionError("Unlisted diamond operand accepted.")
    # With fixed memberships, every passing subset of an available
    # exterior table lies inside its maximal admissible table.
    for d in (1, 2):
        full = (1 << d)-1
        for code in range(1, 1 << full):
            masks = {i+1 for i in range(full) if code >> i & 1}
            if reduce(or_, masks) != full:
                continue
            active = {(m, full << 2) for m in (1, 2, *(x << 2 for x in masks))}
            pairs = [(i, u) for i in sorted(unions(masks)) for u in (0, 1)]
            for bits in range(1 << len(pairs)):
                avail = active | {(0, 1+2*u+4*i) for j, (i, u) in enumerate(pairs) if bits >> j & 1}
                generated = [set(t) for t, _ in maximal_tables(d, avail) if active <= set(t)]
                merged = set()
                sub = bits
                while True:
                    rows = {row for j, row in enumerate(pairs) if sub >> j & 1}
                    safe = safe_masks(masks, rows)
                    if safe and (not sub & 3 or reduce(or_, safe) == full):
                        merged.update(active | {(0, 1+2*u+4*i) for i, u in rows})
                    if not sub:
                        break
                    sub = (sub-1) & bits
                assert generated == ([merged] if merged else [])
    print("Guarded formula tests and maximal-table checks through two reserve indices passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    if len(sys.argv) == 1:
        audit()
    elif len(sys.argv) == 3 and sys.argv[1] == "--query":
        q = json.loads(sys.argv[2])
        w = witness(q["tests"], q["formula"])
        print(json.dumps({"guarded_valid": w is None, "presentation": w,
                          "basis": "hand criterion in paper/RESERVE_MASKS.md"}, indent=2))
    else:
        raise SystemExit("Use --query '{\"tests\":[\"A\",\"B\",\"C\"],\"formula\":\"C\"}'")
