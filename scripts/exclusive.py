"""Finite exclusive-prime benchmarks. B=1 is only a numerical test."""
from math import gcd, prod
from wave_support import outside


def check(b, c, n, x, r):
    # The constant in the Lean theorem is for b=1.
    d = r * 3**(n*(n+1))
    assert 2**n * (6*d*3**n*d)**2 < (c+1)*x+c
    values = []
    for i in range(n+1):
        z = (c+1)*x+c
        if c or x % 2:
            values.append((i, z))
        x = (3*x+b)//2 if x % 2 else x//2
    misses = 0
    for i, z in values:
        shared = prod(gcd(z,w) for j,w in values if j != i)
        # A nondividing product of pairwise gcds forces a unique prime power.
        assert shared % z != 0
        # Exclude an index-dependent product plus all shared primes.
        misses += not outside(z, shared*(r-i))
    assert misses <= 1
    return len(values), misses


if __name__ == "__main__":
    for b in (1, -1, 5):
        for c in (0, 1):
            pairs = [check(b, c, n, x, 30) for n in (4, 8, 12)
                     for x in [2**1200 + j for j in range(64)] +
                     [2**1200 - b, 3**800 - b, 2**1200 - 1]]
            print(b, c, len(pairs), sum(t for t, _ in pairs), sum(m for _, m in pairs))
