"""Guarded decisions under the partial internal hit criterion of RESERVE_INTERNAL.md."""
from collections import defaultdict
from itertools import product
import json
import sys

from reserve_decision import evaluate_rows, lift, search
from reserve_internal import contained, join, plan, safe_masks, subsets, unions


def tables(d, available):
    """Enumerate sufficient supports, retaining one mark and a common set of hits."""
    full = (1 << d)-1
    if (1, 4*full) not in available:
        return
    pool = {m >> 2 for m, h in available if m and not m & 3 and h == 4*full}
    for masks in subsets(pool):
        if join(masks) != full:
            continue
        joins = unions(masks)
        exterior = {(h >> 2, h >> 1 & 1) for m, h in available
                    if not m and h & 1 and h >> 2 in joins}
        safe = safe_masks(masks, exterior)
        if not safe:
            continue
        active = [(m, h >> 2) for m, h in available
                  if (m in (1, 2) or (not m & 3 and m >> 2 in masks))
                  and not h & 3 and h >> 2 in joins]
        seen = set()
        for common in sorted(unions(safe)-{0}):
            core = {i for m, i in active if m == 1 and contained(common, i)}
            reserve = {(m >> 2, i) for m, i in active if m > 2 and contained(common, i)}
            for mark in sorted(i for m, i in active if m == 2 and contained(common, i)):
                rows = exterior
                if not plan(core, mark, reserve, rows):
                    rows = exterior-{(0, 0), (0, 1)}
                if not plan(core, mark, reserve, rows):
                    continue
                key = (mark, frozenset(core), frozenset(reserve), frozenset(rows))
                if key in seen:
                    continue
                seen.add(key)
                b = (2, 4*mark)
                table = [(1, 4*i) for i in sorted(core)]+[b]
                table.extend((4*m, 4*i) for m, i in sorted(reserve))
                table.extend((0, 1+2*u+4*i) for i, u in sorted(rows))
                yield table, {b: 1}


def scheme(tests, certificate, copies=1):
    support = {(m, h) for m, h, _ in certificate["rows"]}
    if support != {tuple(r) for r in certificate["support"]}:
        raise ValueError("The declared support differs from the rows.")
    if any((m and (h & 3 or (m & 3 and m not in (1, 2)))) or (not m and not h & 1)
           for m, h in support):
        raise ValueError("A membership or a hit violates the guard.")
    core = {h >> 2 for m, h in support if m == 1}
    marks = [h >> 2 for m, h, _ in certificate["rows"] if m == 2]
    reserve = {(m >> 2, h >> 2) for m, h in support if m > 2}
    exterior = {(h >> 2, h >> 1 & 1) for m, h in support if not m}
    if len(marks) != 1 or join(m for m, _ in reserve) != (1 << (len(tests)-2))-1:
        raise ValueError("Require a unique mark and every reserve index.")
    chosen = plan(core, marks[0], reserve, exterior, copies)
    if not chosen:
        raise ValueError("The support fails the partial-hit criterion.")
    return chosen


def presentation(tests, formula, certificate):
    scheme(tests, certificate)
    return evaluate_rows(tests, formula, certificate)


def witness(tests, formula):
    return search(tests, formula, tables, presentation)


def expand_witness(tests, formula, certificate, limit=10000):
    presentation(tests, formula, certificate)
    assignments = defaultdict(list)
    for own, hit, vals in certificate["rows"]:
        assignments[own, hit].append(vals)
    chosen = scheme(tests, certificate, max(map(len, assignments.values())))
    return lift(tests, formula, certificate, assignments, chosen, limit)


def audit():
    from reserve_decision import witness as full_witness

    def some(f):
        return ("not", ("U", ("not", f)))

    tests = ["A", "B", "C", "D"]
    disjoint = ("U", ("not", ("and", "C", "D")))
    only_d = ("and", ("dia", "D"), ("not", ("dia", "C")))
    no_d_alone = ("U", ("not", only_d))
    empty = some(("not", ("or", ("dia", "C"), ("dia", "D"))))
    premise = ("and", disjoint, ("and", no_d_alone, empty))
    # Every nonempty exterior hit includes C. An empty hit then forces
    # a core point and a C point missing D, forbidden by the older guard.
    assert not full_witness(tests, ("not", premise))
    assert witness(tests, ("not", premise))
    for atom in ("A", "C"):
        forced = some(("and", atom, ("not", ("dia", "D"))))
        assert not witness(tests, ("or", ("not", premise), forced))
    assert not witness(tests, ("not", ("and", some(("and", "B", "p")),
                                              some(("and", "B", ("not", "p"))))))
    assert witness(tests, ("U", ("or", ("not", "A"), ("dia", "C"))))
    assert not witness(["A", "B", "C"], ("U", ("or", ("not", "A"), ("dia", "C"))))
    # Pin the example's hit sets, including the mark, using universal clauses.
    clauses = [premise, ("U", ("or", ("not", "B"), ("not", ("dia", "D")))),
               ("U", ("or", ("not", "D"), ("dia", "D"))),
               ("U", ("or", ("dia", "C"), ("dia", "B")))]
    f = clauses.pop()
    for clause in clauses:
        f = ("and", clause, f)
    formula = ("not", f)
    cert = witness(tests, formula)
    assert cert and len(cert["rows"]) == 11
    assert len(expand_witness(tests, formula, cert)[0]) == 1027
    print("Checked the partial-hit guard and a lifted 1027-point countervaluation.")
    # For every accepted disjoint two-bit support, test that pruning keeps
    # a superset with the same mark, even with extra locally possible rows.
    count = 0
    for exterior in subsets(product(range(4), (0, 1))):
        for a, b, extras in product(subsets({1, 2}), (1, 2, 3),
                                    subsets(product((1, 2), (1, 2)))):
            reserve = extras | {(1, 3), (2, 3)}
            if not plan(a | {3}, b, reserve, exterior):
                continue
            mark = (2, 4*b)
            original = {(1, 12), mark} | {(1, 4*i) for i in a}
            original.update((4*m, 4*i) for m, i in reserve)
            original.update((0, 1+2*u+4*i) for i, u in exterior)
            more = original | {(m, 4*h) for m in (1, 2, 4, 8) for h in range(4)} | {(0, 1)}
            for avail in (original, more):
                assert any(original <= set(t) <= avail and cap == {mark: 1}
                           for t, cap in tables(2, avail))
            count += 1
    assert count == 292
    print(f"Checked preservation of {count} supports under table pruning.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    if len(sys.argv) == 1:
        audit()
    elif len(sys.argv) == 3 and sys.argv[1] == "--query":
        q = json.loads(sys.argv[2])
        w = witness(q["tests"], q["formula"])
        print(json.dumps({"guarded_valid": w is None, "presentation": w,
                          "basis": "hand criterion in paper/RESERVE_INTERNAL.md"}, indent=2))
    else:
        raise SystemExit("Use --query with a JSON object containing tests and formula.")
