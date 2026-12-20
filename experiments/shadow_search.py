"""Search for arbitrary finite sparse cores on three letters.

The size reduction is a hand proof in paper/SHADOW_FRAMES.md. Each positive
answer is separately checked by evaluating every row on a concrete graph.
"""
from collections import Counter
from functools import cache
from itertools import product

from profile_rules import union
from shadow_rules import RESULTS, RULE, shadow_graph, sparse, support


@cache
def core_lists(distinct, bulk):
    """Only repeat a mask if removing one copy could change an exterior hit."""
    total = union(distinct) | bulk
    private = tuple(x for x in distinct if union(y for y in distinct if y != x) | bulk != total)
    return tuple(distinct + tuple(x for x, doubled in zip(private, flags) if doubled)
                 for flags in product(range(2), repeat=len(private)))


@cache
def settings(core, bulk):
    hits = tuple(union(core[:i] + core[i+1:]) | bulk for i in range(len(core)))
    omitted = tuple(sum(1 << i for i, x in enumerate(core) if x & ~h) for h in range(8))
    supplied = tuple(union(x for x in core if not x & ~h) for h in range(8))
    return hits, omitted, supplied


def build(core, omitted, incoming, outgoing, full):
    """Extra core points with no missing edges can carry extra full labels."""
    base = full[0]
    used = base | union(outgoing)
    extras = []
    for x in full:
        if x & ~used:
            extras.append(x)
            used |= x
    if not core and not extras:
        extras.append(base)
    k = len(extras)
    labels = (*core, *([base]*k), *outgoing, *extras, *incoming, *([base]*k), base)
    return omitted + (0,)*k, labels


def try_core(core, bulk, options, by_member):
    total = union(core) | bulk
    hits, avoid, supplied = settings(core, bulk)
    if not all(options[h] for h in hits):
        return
    # Keep all allowed core edges. A required bit must be supplied somewhere.
    candidates = [[h for h in by_member[x] if h == supplied[h] | (bulk & h)] for x in core]
    if not all(candidates):
        return
    if core and sum(min(avoid[h].bit_count() for h in row) for row in candidates) >= 2*len(core):
        return
    for selected in product(*candidates):
        missing = tuple(bulk & ~h for h in selected)
        if sum(d.bit_count() for d in missing) != union(missing).bit_count():
            continue
        common = bulk & ~union(missing)
        full = [x for x in options[total] if not x & ~common]
        if not full:
            continue
        choices_in = [[x for x in options[total] if not (d & ~x or x & ~(common | d))]
                      for d in missing]
        choices_out = [[x for x in options[h] if not x & ~common] for h in hits]
        if not all(choices_in) or not all(choices_out):
            continue
        omitted = tuple(avoid[h] for h in selected)
        if not sparse(omitted):
            continue
        for incoming in product(*choices_in):
            for outgoing in product(*choices_out):
                common_bits = union(outgoing) | union(full)
                if common_bits | union(incoming) != bulk:
                    continue
                if all(supplied[h] | common_bits | union(incoming[:i] + incoming[i+1:]) == h
                       for i, h in enumerate(selected)):
                    return build(core, omitted, incoming, outgoing, full)


def search(rule):
    by_hit = [[x for x in range(8) if rule >> (8*x+h) & 1] for h in range(8)]
    by_member = [[h for h in range(8) if x in by_hit[h]] for x in range(8)]
    available = [x for x in range(1, 8) if by_member[x]]
    for bulk in range(8):
        options = [[x for x in row if not x & ~bulk] for row in by_hit]
        for mask in range(1 << len(available)):
            distinct = tuple(x for i, x in enumerate(available) if mask >> i & 1)
            if not options[union(distinct) | bulk]:
                continue
            for core in core_lists(distinct, bulk):
                witness = try_core(core, bulk, options, by_member)
                if witness:
                    return witness


def check(rule, omitted, labels):
    m = len(omitted)
    assert 1 <= m <= 13 and len(labels) == 3*m+1
    assert all(0 <= row < (1 << m) for row in omitted)
    assert all(0 <= x < 8 for x in labels)
    assert sparse(omitted)
    assert not support(shadow_graph(omitted), labels) & ~rule


def audit():
    table = (RESULTS / "three_letter_residual.txt").read_text(encoding="utf-8").splitlines()
    lines = ["rule             omitted_rows_hex labels"]
    count = Counter()
    new = []
    for row in table[1:]:
        code, _, two, small = row.split()
        rule = int(code, 16)
        answer = search(rule)
        if answer is None:
            lines.append(f"{code} - -")
            continue
        omitted, labels = answer
        check(rule, omitted, labels)
        count[two, small] += 1
        if two == small == '0':
            new.append(rule)
        edges = ','.join(f"{e:x}" for e in omitted)
        lines.append(f"{code} {edges} {''.join(map(str, labels))}")
    assert len(table) == len(lines) == 901 and sum(count.values()) == 702 and new == [RULE]
    print(f"Sparse cores: {sum(count.values())}/900 maximal orbits, {len(new)}/188 in the last group.")
    print("Counts by the previous (two, small) flags:", dict(sorted(count.items())))
    return lines


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    path = RESULTS / "three_letter_shadows.txt"
    assert audit() == path.read_text(encoding="utf-8").splitlines()
