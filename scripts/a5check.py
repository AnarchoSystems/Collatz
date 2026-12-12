"""Exact sampled check of the A5 construction in Collatz/A5.md.

Case M=8, r=1, L=1: h=1, k=2, g=G=7, P=6, delta=1/20.
Admissible (t,a) with t=4+6i, a=2+6j and 1+delta < 2^t/3^a < 1+2*delta
first occur at (688,434) and (1192,752). For random prefixes and random
pair choices, every word with g | C and gcd(C/g,b)=1 is replayed under
T_b: the parities, the return, b mod 8 and min > L*b are all asserted.
Asymptotic constants are not tested. Run: python3 scripts/a5check.py
"""
from fractions import Fraction
from math import gcd
import random


def correction(w):
    C = a = 0
    for h in reversed(w):
        C = 2*C + h*3**a
        a += h
    return C, a


def lap(b, x, t):
    states = []
    for _ in range(t):
        states.append(x)
        x = (3*x+b)//2 if x % 2 else x//2
    return states, x


def admissible(limit, delta):
    for i in range(limit):
        t = 4+6*i
        for j in range(limit):
            a = 2+6*j
            if 1+delta < Fraction(2**t, 3**a) < 1+2*delta:
                yield t, a


def sample(t, a, M=8, L=1, g=7, prefixes=2, words=1500):
    D = 2**t-3**a
    b = D//g
    assert D % g == 0 and b % M == 1 and gcd(b, 6) == 1
    n = t//8
    for _ in range(prefixes):
        pre = [random.randint(0, 1) for _ in range(n)]
        ones = a-sum(pre)-n
        zeros = t-3*n-ones
        assert ones >= 0 and zeros >= 0
        divisible = good = 0
        for _ in range(words):
            w = list(pre)
            for _ in range(n):
                w += random.choice([[0, 1], [1, 0]])
            w += [1]*ones+[0]*zeros
            C, count = correction(w)
            assert count == a and len(w) == t
            if C % g:
                continue
            divisible += 1
            if gcd(C//g, b) != 1:
                continue
            x = C//g
            states, end = lap(b, x, t)
            assert end == x and [z % 2 for z in states] == w
            assert min(states) > L*b
            good += 1
        print(f't={t} a={a} g|C {divisible}/{words} primitive {good}')


if __name__ == '__main__':
    random.seed(2)
    for t, a in admissible(200, Fraction(1, 20)):
        sample(t, a)
