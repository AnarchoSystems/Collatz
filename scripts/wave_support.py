"""Exact finite controls for wave support. Run python3 scripts/wave_support.py.

Remove every prime dividing the excluded product by repeated gcd. This
tests existence of an outside prime without factoring the large values.
"""
from math import gcd, isqrt, lcm, prod


def outside(y, excluded):
    while (d := gcd(y, excluded)) > 1:
        y //= d
    return y > 1


def check(b, k, m):
    x = 2**k*m-b
    wave = [x]
    for j in range(1, k+1):
        assert x % 2 == 1
        x = (3*x+b)//2
        assert x+b == 2**(k-j)*3**j*m
        for i, y in enumerate(wave):
            assert b*(3**(j-i)-2**(j-i)) % gcd(x, y) == 0
        wave.append(x)
    assert x % 2 == 0
    gap_product = prod(3**d-2**d for d in range(1, k+1))
    # When b and m share a prime the offset still contains b.
    adjustment = abs(b)**k if gcd(m,b) > 1 else 1
    assert (lcm(*wave)*gap_product*adjustment) % prod(wave) == 0
    r = isqrt(k)//2
    excluded = 6*abs(b)*prod(3**h-2**h for h in range(1, r+1))
    return sum(outside(y, excluded) for y in wave), len(wave)


def primes(y):
    factors = set()
    d = 2
    while d*d <= y:
        while y % d == 0:
            factors.add(d)
            y //= d
        d += 1
    if y > 1:
        factors.add(y)
    return factors


def overlap(b):
    tested = 0
    for k in range(3, 13):
        for m in (1, 3, 2**k + 1):
            if gcd(b, m) != 1:
                continue
            x = 2**k*m-b
            seen = set()
            total = 1
            for n in range(k + 1):
                y = 2**(k-n)*3**n*m - b
                factors = primes(y)
                seen.update(factors)
                total *= prod(factors)
                if x >= 4**n:
                    assert n+1 <= 3*len(seen)
                assert total <= prod(seen)*3**(n*n)
                # Numerical benchmark B=1 only, no assumption about abc.
                assert (x+1)**n <= 36**n*(prod(seen)*3**(n*n))**4
                tested += 1
    return tested


if __name__ == "__main__":
    for b in (1, -1, 5):
        print(f"b={b}: {overlap(b)} prefix overlap checks passed")
        cases = [check(b, k, m) for k in (16, 32, 64, 128)
                 for m in (1, 3, 2**k-1)]
        print(f"b={b}: {sum(a for a, _ in cases)}/{sum(n for _, n in cases)} "
              "positions have a prime outside the excluded product")
