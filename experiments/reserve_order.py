"""Formulas and finite audits for the proposed minimum counterframe order."""
from itertools import product

from phase_separation import evaluate, fold, inspect
from reserve_critical import critical_target
from reserve_support import CORE, MARK


def minimum_order(r):
    """Closed form from the hand proof. No enumeration."""
    assert r > 0
    size = 1 << r
    return r + 1 + (size << (2*size))


def formula(r, bit, basic=True, *, counter=False):
    """The negated support requirement, in repository prefix syntax."""
    if r < 1 or bit not in (0, MARK):
        raise ValueError("Use positive r and a mark bit of 0 or MARK.")
    atoms = ("A", "B", "C")

    def all_points(f):
        return ("not", ("dia", ("dia", ("not", f)))) if basic else ("U", f)

    def some(f):
        return ("not", all_points(("not", f)))

    def word(fs, mask):
        return fold("and", [f if mask & (1 << i) else ("not", f) for i, f in enumerate(fs)])

    def row(own, hits):
        return ("and", word(atoms, own), word([("dia", p) for p in atoms], hits))

    ordinary = [row(a, 4) for a in (1, 2, 4)] + [row(0, h) for h in (5, 7)]
    exceptional = row(0, CORE | bit)
    conditions = [all_points(fold("or", [*ordinary, exceptional])), *map(some, ordinary)]
    if counter:
        m = r.bit_length()-1
        if m < 1 or (1 << m) != r:
            raise ValueError("The counter version requires r = 2^m for m >= 1.")

        def implies(a, b):
            return ("or", ("not", a), b)

        def iff(a, b):
            return ("and", implies(a, b), implies(b, a))

        def next_is(value):
            return ("not", ("dia", ("and", "w", ("not", value))))

        conditions += [some("w"), all_points(iff("w", exceptional))]
        rules = [("dia", "w"), "c0"]
        for i in range(m):
            digit, carry = f"p{i}", f"c{i}"
            if i+1 < m:
                rules.append(iff(f"c{i+1}", ("and", digit, carry)))
            flip = ("not", iff(digit, carry))
            rules.extend([implies(flip, next_is(digit)),
                          implies(("not", flip), next_is(("not", digit)))])
        conditions.append(all_points(implies("w", fold("and", rules))))
        return ("not", fold("and", conditions))
    for i in range(1, r+1):
        prev, cur = f"z{i-1}", f"z{i}"
        conditions.append(all_points(("or", ("not", prev), cur)))
        conditions.append(some(("and", exceptional, ("and", cur, ("not", prev)))))
    return ("not", fold("and", conditions))


def operands(f):
    if isinstance(f, str):
        return set()
    result = set().union(*(operands(g) for g in f[1:]))
    if f[0] == "dia":
        result.add(f[1])
    return result


def check_formula(r, bit):
    labels, edges = critical_target(1, r, bit, 1)
    n = len(labels)
    assert n == minimum_order(r)
    start = 2*(1 << r)+1
    bulk = ((1 << n)-1) ^ ((1 << (start+r))-1)
    rows = [bulk | sum(1 << v for v in row) for row in edges]
    val = {p: sum(1 << i for i, mask in enumerate(labels) if mask & (1 << j))
           for j, p in enumerate(("A", "B", "C"))}
    val.update({f"z{i}": ((1 << i)-1) << start for i in range(r+1)})
    for basic in (False, True):
        f = formula(r, bit, basic)
        assert inspect(f) == (set(val), 3 if basic else 1, not basic)
        if not basic:
            assert operands(f) == {"A", "B", "C"}
        assert evaluate(f, rows, val) == 0
        assert evaluate(formula(r, MARK ^ bit, basic), rows, val) == (1 << n)-1
        assert evaluate(f, rows, {**val, "z1": 0}) == (1 << n)-1


def check_counter(bit):
    # The two exceptional points form a cycle. In the unmodified target
    # each has a loop, which prevents an increment on every successor.
    labels, edges = critical_target(1, 2, bit, 1)
    n = len(labels)
    start = 9
    assert n == minimum_order(2)
    bulk = ((1 << n)-1) ^ ((1 << (start+2))-1)
    rows = [bulk | sum(1 << v for v in row) for row in edges]
    w = 3 << start
    val = {p: sum(1 << i for i, mask in enumerate(labels) if mask & (1 << j))
           for j, p in enumerate(("A", "B", "C"))}
    val.update(w=w, c0=w, p0=1 << (start+1))
    cycle = rows[:]
    for i in range(2):
        cycle[start+i] ^= 1 << (start+i)
    for basic in (False, True):
        f = formula(2, bit, basic, counter=True)
        assert inspect(f) == (set(val), 3 if basic else 1, not basic)
        assert evaluate(f, cycle, val) == 0
        assert evaluate(f, rows, val) == (1 << n)-1


def check_carries(m, bit):
    """Small frames testing the syntax only. No image claim for these frames."""
    r = 1 << m
    n = r+5
    w = ((1 << r)-1) << 5
    # The first three vertices are A,B,C. The next two see AC and ABC.
    # Vertex 4 is seen from everywhere and sees all vertices.
    centre = 1 << 4
    rows = [4 | centre]*3 + [5 | centre, (1 << n)-1]
    rows.extend(CORE | bit | centre | (1 << (5+(i+1) % r)) for i in range(r))
    val = {"A": 1, "B": 2, "C": 4, "w": w}
    for i in range(m):
        val[f"p{i}"] = sum(1 << (5+j) for j in range(r) if j >> i & 1)
        val[f"c{i}"] = sum(1 << (5+j) for j in range(r) if (j+1) % (1 << i) == 0)
    for basic in (False, True):
        f = formula(r, bit, basic, counter=True)
        assert inspect(f) == (set(val), 3 if basic else 1, not basic)
        assert evaluate(f, rows, val) == 0
        bad = {**val, f"c{m-1}": 0}
        assert evaluate(f, rows, bad) == (1 << n)-1


def check_lists(size):
    """All non-mixed lists and one per complementary pair of mixed lists."""
    full = (1 << size)-1
    ordinary = set()
    mixed = set()
    for a, e in product(range(full), repeat=2):
        if not a or not e:
            ordinary.add((a, e))
        else:
            mixed.add((a, e))
    pairs = {frozenset({(a, e), (full ^ a, full ^ e)}) for a, e in mixed}
    assert all(len(pair) == 2 and pair <= mixed for pair in pairs)
    selected = {(a, e) for a, e in ordinary | mixed
                if a.bit_count()+e.bit_count() < size or
                (a.bit_count()+e.bit_count() == size and not e & 1)}
    assert ordinary <= selected
    assert all(len(pair & selected) == 1 for pair in pairs)
    assert len(selected) == len(ordinary) + len(pairs) == (1 << (2*size-1))-1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    for r in (1, 2, 3):
        check_lists(1 << r)
    assert [minimum_order(r) for r in (1, 2, 3)] == [34, 1027, 524292]
    for r in (1, 2):
        for bit in (0, MARK):
            check_formula(r, bit)
    for bit in (0, MARK):
        check_counter(bit)
        for m in range(2, 6):
            check_carries(m, bit)
    print("Carry rules passed for 2 to 5 bits on small test frames, with negative controls.")
    assert minimum_order(4) == 68719476741
    print("One-bit counter passed on the cyclic exceptional pair, for both mark bits.")
    print("Complement pairs passed for r=1,2,3. Both formula languages passed on orders 34 and 1027.")
