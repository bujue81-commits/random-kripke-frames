"""Check reflexive-star multiplicities using exact labelled-source counts."""

from math import comb
from six_vertex_counts import census, verify_moments


def check(n, r):
    target = tuple(tuple(int(i == 0 or j == 0 or i == j) for j in range(r+1))
                   for i in range(r+1))
    hist = census(n, target)
    if n <= 5:
        verify_moments(n, target, hist)
    maximum = max(k for edges, k in hist)
    onto = sum((-1)**(r-j) * comb(r, j) * j**(n-1) for j in range(r+1))
    assert maximum == onto
    assert {edges: count for (edges, k), count in hist.items() if k == maximum} == {3*n-2: n}
    print(f'n={n}, r={r}, maximum={maximum}, labelled maximizers={n}')


if __name__ == '__main__':
    for n in range(4, 7):
        for r in range(3, n):
            check(n, r)
