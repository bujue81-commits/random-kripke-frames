"""Reproduce the integrated paper's shorter classification, from order one up."""
import csv
from collections import Counter
from itertools import product
from pathlib import Path
from five_point_census import (canonical, partitions, quotient, classify, blocked_witness,
    local_permutation, three_label_balance, reciprocal_auxiliary, signature_reserve)

OSC = set('0011001100110111 0011011100111011 0011101100110111 0111010101111101'.split())
SPECIAL = {
    3: ('011010111 011011101', ''),
    4: ('''0011101100111011 0011101101111011 0011110111010111 0011111100111011
    0011111101101111 0011111101111101 0111010110111011 0111010111010111
    0111010111101111 0111010111111011 0111010111111101 0111010111111111
    0111011110101111 0111011110111011 0111011110111101 0111011110111111
    0111011111011101 1001111011111011 1011011101111101''',
    '0011110101111101 0111010011111111')
}


def run():
    table = {'': 'one'}
    for r in range(1, 5):
        counts = Counter()
        for bits in product(range(2), repeat=r*r):
            mat = [[1]*(r+1)] + [[1,*bits[i:i+r]] for i in range(0,r*r,r)]
            key = canonical(mat)
            if key in table:
                continue
            rows = [sum((1-x)<<j for j,x in enumerate(row[1:])) for row in mat[1:]]
            zero = any(classify(rows)) or blocked_witness(mat) or local_permutation(mat, True)
            zero = zero or three_label_balance(mat) or reciprocal_auxiliary(mat)
            for blocks in partitions(r+1):
                if max(blocks) == r:
                    continue
                image = quotient(mat, blocks)
                if image is not None:
                    smaller = canonical([[int(j in row) for j in range(len(image))] for row in image])
                    zero |= table[smaller] == 'zero'
            forest = signature_reserve(mat, True)
            pos, neg = SPECIAL.get(r, ('',''))
            choices = [zero, forest, key in pos.split(), key in neg.split(), key in OSC]
            assert sum(choices) == 1, (key, choices)
            idx = choices.index(True)
            counts[idx] += 1
            table[key] = ('zero','one','one','zero','oscillates')[idx]
        print(r+1, [counts[i] for i in range(5)])
    with (Path(__file__).parent/'results'/'five_point_fair.csv').open() as src:
        assert {row['peripheral_bits']:row['limit'] for row in csv.DictReader(src)} == {
            k:v for k,v in table.items() if len(k)==16}
    assert len(table)==3161
    print('All 3161 classes covered. All five-point verdicts agree.')


if __name__ == '__main__':
    run()
