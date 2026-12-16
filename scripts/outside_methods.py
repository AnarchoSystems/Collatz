#!/usr/bin/env python3
"""Independent finite checks for the OutsideMethods paired-word paper lemmas.

Not a Lean proof and not evidence for convergence of all starts.
Run with python3 scripts/outside_methods.py.
"""
from collections import Counter
from itertools import product
from math import cos, gcd, pi

def valuation(n, p):
    assert n
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

def correction(e, b):
    m = len(e)
    return b * sum((1 + bit) * 4**j * 3**(m-1-j)
                   for j, bit in enumerate(e))

def trajectory(n, m, b):
    bits = []
    for _ in range(2*m):
        bit = n % 2
        bits.append(bit)
        n = (3*n+b)//2 if bit else n//2
    return n, tuple(bits)

def verify_words():
    tested = 0
    for b in (-1, 1, 5):
        for m in range(1, 10):
            B, A = 4**m, 3**m
            words = list(product((0, 1), repeat=m))
            values = [correction(e, b) for e in words]
            assert len(set(c % A for c in values)) == len(words)
            for e, C in zip(words, values):
                x = (-pow(A, -1, B)*C) % B + B
                y, bits = trajectory(x, m, b)
                assert bits == tuple(z for bit in e for z in (1-bit, bit))
                assert B*y == A*x+C
                for j in range(m):
                    f = e[:j] + (1-e[j],) + e[j+1:]
                    delta = correction(f,b)-C
                    assert abs(delta) == abs(b)*4**j*3**(m-1-j)
                    assert delta % A != 0
                tested += 1
            if m <= 7:
                for i, e in enumerate(words):
                    for j in range(i):
                        f = words[j]
                        diffs = [k for k in range(m) if e[k] != f[k]]
                        delta = values[i]-values[j]
                        assert valuation(delta, 2) == 2*min(diffs)
                        assert valuation(delta, 3) == m-1-max(diffs)
    return tested

def verify_mixing():
    tested = 0
    for b in (-1, 1, 5):
        for m in range(1, 11):
            values = [correction(e,b) for e in product((0,1), repeat=m)]
            for q in (5, 7, 11, 13, 25, 35):
                d = gcd(q, abs(b))
                Q = q//d
                count = Counter((c//d)%Q for c in values)
                bound = 0 if Q == 1 else (Q-1)/Q*cos(pi/Q)**m
                for r in range(Q):
                    assert abs(count[r]/len(values)-1/Q) <= bound + 1e-12
                if Q > 1 and gcd(b,q) == 1:
                    for s in range(m+1):
                        fibers = {}
                        for C in values:
                            fibers.setdefault(C % (3**s), Counter())[C % q] += 1
                        assert len(fibers) == 2**s
                        bound = (q-1)/q*cos(pi/q)**(m-s)
                        for counts in fibers.values():
                            assert sum(counts.values()) == 2**(m-s)
                            for r in range(q):
                                assert abs(counts[r]/2**(m-s)-1/q) <= bound+1e-12
                tested += 1
    return tested

def verify_expanding():
    tested = 0
    for b in (-1, 1, 5):
        for m in range(1, 9):
            B, A = 8**m, 9**m
            vals = []
            for e in product((0,1), repeat=m):
                C = b*sum((5+2*bit)*8**j*9**(m-1-j) for j,bit in enumerate(e))
                x = (-pow(A,-1,B)*C)%B + B
                if x <= 7*abs(b):
                    x += 8*B
                z = x
                for bit in e:
                    old = z
                    expected = (1,0,1) if bit else (1,1,0)
                    for p in expected:
                        assert z%2 == p
                        z = (3*z+b)//2 if p else z//2
                    assert z > old
                assert B*z == A*x+C
                vals.append(C)
                tested += 1
            assert len({c%A for c in vals}) == len(vals)
            if m <= 6:
                for i,c in enumerate(vals):
                    for j in range(i):
                        assert valuation(c-vals[j],3)%2 == 0
    return tested

if __name__ == "__main__":
    print("word realizations:", verify_words())
    print("mixing parameter cases:", verify_mixing())
    print("expanding word realizations:", verify_expanding())
