"""Sample the hypothesis Combined.Sieve at moderate lengths.

For random D < 2^t coprime to 6 with g | D, random prefix of length n=t/8
and random split of ones and zeros, search random pair choices w for
g | C and gcd(C/g, D/g) = 1, where C is the correction of
prefix + pairs(w) + 1^o + 0^z. Sieve only claims this for t beyond some T;
a failure at small t is not a counterexample, but should be recorded.
Run: python3 scripts/sievecheck.py
"""
from math import gcd
import random


def correction(w):
    C = a = 0
    for h in reversed(w):
        C = 2*C + h*3**a
        a += h
    return C


def trial(t, g, tries=4000):
    n = t//8
    while True:
        D = random.randrange(1, 2**t)
        D -= D % g
        if D > 0 and gcd(D, 6) == 1:
            break
    pre = [random.randint(0, 1) for _ in range(n)]
    rest = t-3*n
    o = random.randint(0, rest)
    z = rest-o
    b = D//g
    for i in range(tries):
        w = list(pre)
        for _ in range(n):
            w += random.choice([[1, 0], [0, 1]])
        w += [1]*o+[0]*z
        C = correction(w)
        if C % g == 0 and gcd(C//g, b) == 1:
            return i+1
    return None


if __name__ == '__main__':
    random.seed(5)
    for g in (1, 7, 175, 1729):
        for t in (48, 96, 160, 256):
            res = [trial(t, g) for _ in range(20)]
            fails = res.count(None)
            mean = sum(r for r in res if r)/max(1, len(res)-fails)
            print(f'g={g} t={t} failures={fails}/20 mean tries={mean:.1f}')
