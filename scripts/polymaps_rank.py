"""Finite residue-graph certificates for T(2k)=k, T(2k+1)=P(k).

A root modulo m=2^h gives an edge from an odd vertex to 0.
Every vertex is reachable from 0 by h halvings. Without such a
root the nonzero vertices are closed and every cycle there has
a nonlinear step. Test one full period of k for each modulus.
"""
from collections import Counter
from itertools import product


def graph(P, h):
    m = 1 << h
    edges = [set() for _ in range(m)]
    for k in range(m):
        edges[2*k % m].add(k)
        edges[(2*k+1) % m].add(P(k) % m)
    assert edges[0] == {0, m//2}
    reached = {0}
    for _ in range(h):
        reached = {s for r in reached if r%2 == 0 for s in edges[r]}
    assert len(reached) == m
    roots = [r for r in range(1, m, 2) if 0 in edges[r]]
    if not roots:
        assert all(0 not in row for row in edges[1:])
    return len(roots)


def depth(P, cap=8):
    return next((h for h in range(1, cap+1) if not graph(P, h)), None)


def sweep(a2s, a1s):
    counts = Counter()
    for a, b, c in product(a2s, a1s, range(8)):
        def P(k):
            return a*k*k + b*k + c
        if any(P(k)<0 for k in range(50)):
            continue
        counts[depth(P)] += 1
    return counts


if __name__ == "__main__":
    print("original", sweep([2,4,6], [-3,-1,1,3,5]))
    print("extended", sweep(range(1,7), range(-3,6)))
    assert depth(lambda k: (2*k+1)**2+1) == 2
    for b in (1, -1, 5):
        assert depth(lambda k: 3*k+(3+b)//2) is None
        print("affine", b, "mixed through depth 8")
