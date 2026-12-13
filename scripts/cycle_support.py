"""Finite controls for the support of a lap. No use of an abc constant."""
from math import gcd, prod
from wave_support import primes


def step(x, b):
    return x//2 if x%2 == 0 else (3*x+b)//2


def cycles(b):
    for x in range(1, 501):
        if gcd(b, x) != 1:
            continue
        y = x
        lap = []
        for _ in range(200):
            lap.append(y)
            y = step(y, b)
            if y == x:
                yield lap
            if y <= x:
                break


def cost(n, r):
    d = r * 3**(n*(n+1))
    return 2**n * (6*d*3**n*d)**2


if __name__ == '__main__':
    for b in (1, -1, 5):
        for lap in cycles(b):
            pools = [set().union(*(primes((c+1)*x+c) for x in lap)) for c in (0,1)]
            print(b, min(lap), len(lap), [(len(s),prod(s)) for s in pools])
            assert min(lap) <= cost(3, 1)
    # Scaling the ordinary lap by the odd translation 3^1000.
    b = 3**1000
    assert step(b,b) == 2*b and step(2*b,b) == b
    assert b > cost(2*3+1, 1)
    # Actual prime support is {2,3}, smaller than 3.
    print("scaled lap exceeds benchmark and has only two primes")
