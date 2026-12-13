"""Finite comparison of the dyadic bound for three translations."""
from math import prod
from wave_support import primes
from cycle_support import step


def part(y, p):
    q = 1
    while y % p == 0:
        q *= p
        y //= p
    return q


def test(b, c, k, x):
    n = 2**k
    assert x >= 4**n
    values = []
    for _ in range(n):
        if c or x%2:
            values.append((c+1)*x+c)
        x = step(x,b)
    pool = set().union(*(primes(y) for y in values))
    bad = 0
    for p in pool:
        parts = [part(y,p) for y in values]
        if prod(parts) > 3**(k*n)*max(parts):
            bad += 1
    assert len(values) <= (2*k+4)*len(pool)
    return bad, len(pool)


if __name__ == "__main__":
    for b in (1, -1, 5):
        for c in (0, 1):
            trials = [test(b,c,k,4**(2**k)+j)
                      for k in range(1,5) for j in range(8)]
            print(b, c, len(trials), sum(t for _,t in trials), sum(m for m,_ in trials))
