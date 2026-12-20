"""Guarded four-test solver from the hand criterion in DISJOINT_RESERVES.md.

Queries use the JSON syntax of reserve_decision.py with four disjoint
nonempty tests ordered core, mark, reserve 1, reserve 2.
"""
from collections import defaultdict
import json
import sys

from disjoint_reserves import bounded_plan, decode, passing, unit_target
from reserve_decision import evaluate_rows, lift, search
from reserve_internal import plan


def tables(d, available):
    if d != 2:
        raise ValueError("Supply exactly four tests.")
    for table in passing():
        if table <= available:
            mark = next(r for r in table if r[0] == 2)
            yield sorted(table), {mark: 1}


def presentation(tests, formula, certificate):
    """Check an exact-support certificate on its canonical relation."""
    rows = certificate["rows"]
    table = frozenset((m, h) for m, h, _ in rows)
    if len(tests) != 4 or table != frozenset(map(tuple, certificate["support"])):
        raise ValueError("Expected four tests and the declared support.")
    if table not in passing() or sum(m == 2 for m, _, _ in rows) != 1:
        raise ValueError("The table or its mark demand fails the criterion.")
    return evaluate_rows(tests, formula, certificate)


def witness(tests, formula):
    if not isinstance(tests, (tuple, list)) or len(tests) != 4:
        raise ValueError("Supply exactly four tests.")
    return search(tests, formula, tables, presentation)


def expand_witness(tests, formula, certificate, limit=10000):
    """Lift when a concrete target is available within the expansion limit.

    Growing-set constructions with repeated rows have a finite menu of
    possible images. This routine only chooses an explicit member for
    unit demands on that branch.
    """
    presentation(tests, formula, certificate)
    assignments = defaultdict(list)
    for m, h, bits in certificate["rows"]:
        assignments[m, h].append(bits)
    table = frozenset(assignments)
    mode, i = passing()[table]
    copies = max(map(len, assignments.values()))
    a, b, c, d, ext = decode(table)
    if mode == "full":
        reserve = {(m, h) for m, hits in ((1, c), (2, d)) for h in hits}
        scheme = plan(a, b, reserve, ext, copies)
    elif mode == "bounded":
        scheme = bounded_plan(i, b, ext, copies)
    else:
        if copies != 1:
            raise ValueError("Explicit growing-set targets require unit demands.")

        class Unit:
            @staticmethod
            def expand(limit):
                labels, edges = unit_target(i, i in a, mode)
                if len(edges) > limit:
                    raise ValueError("Target exceeds expansion limit.")
                return labels, edges

        scheme = Unit
    return lift(tests, formula, certificate, assignments, scheme, limit)


def audit():
    from internal_decision import witness as old_witness

    def some(f):
        return ("not", ("U", ("not", f)))

    def every(p, q):
        return ("U", ("or", ("not", p), q))

    def conjunction(*args):
        result = args[0]
        for part in args[1:]:
            result = ("and", result, part)
        return result

    tests = ["A", "B", "C", "D"]
    sees_d = ("dia", "D")
    sees_c = ("dia", "C")
    independent = every("D", ("not", sees_d))
    kernel = conjunction(independent, every("C", sees_d))
    core_hits = conjunction(independent, every("A", sees_d))
    misses = some(("not", sees_c))
    empty = some(("and", ("not", sees_c), ("not", sees_d)))
    for condition, sizes in [(kernel, (17, 43, 25)), (core_hits, (13, 43, 21))]:
        for case, size in zip((("U", sees_c), conjunction(misses, ("not", empty)), empty),
                              sizes, strict=True):
            formula = ("not", conjunction(condition, case))
            cert = witness(tests, formula)
            assert cert and not old_witness(tests, formula)
            assert len(expand_witness(tests, formula, cert)[0]) == size
        assert not witness(tests, ("or", ("not", condition), every("B", sees_d)))
        missing_bit = every(("not", sees_c), ("dia", "B"))
        assert not witness(tests, ("not", conjunction(condition, misses, missing_bit)))
    # Both A and C must not be forced to hit D at once.
    assert not witness(tests, ("not", conjunction(kernel, every("A", sees_d))))
    assert not witness(tests, ("not", conjunction(independent, every("B", ("not", sees_d)),
                                                  every("C", sees_d))))
    flexible = ("not", conjunction(independent, every("B", ("not", sees_d)),
                                    ("U", sees_c)))
    cert = witness(tests, flexible)
    assert cert and len(expand_witness(tests, flexible, cert)[0]) == 34
    # Multiplicity in a growing class is allowed even when the mark has only one copy.
    twice = conjunction(some(("and", "D", "p")), some(("and", "D", ("not", "p"))))
    assert witness(tests, ("not", conjunction(kernel, twice)))
    assert not witness(tests, ("not", conjunction(some(("and", "B", "p")),
                                                 some(("and", "B", ("not", "p"))))))
    for table in passing():
        assert any(set(t) == table for t, _ in tables(2, table))
    print("Guarded queries checked, including six growing-set targets and repeated rows.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    if len(sys.argv) == 1:
        audit()
    elif len(sys.argv) == 3 and sys.argv[1] == "--query":
        q = json.loads(sys.argv[2])
        w = witness(q["tests"], q["formula"])
        print(json.dumps({"guarded_valid": w is None, "presentation": w,
                          "basis": "hand criterion in paper/DISJOINT_RESERVES.md"}, indent=2))
    else:
        raise SystemExit("Use --query with a JSON object containing tests and formula.")
