"""Known Wieferich primes cannot produce a counterexample to PowPre n (n >= 2).

Setting (Collatz/polymaps/COMPUTABILITY.md, R18): a solution of
2^W v^(n+1) + 1 = v^n + 2^N has v_p(N) = n e_p - w_p for each p | v
(e_p = v_p(v), w_p = v_p(2^ord_p(2) - 1)), ord_p(2) | N, N < (2n+1) log2 v,
and the non-Wieferich part b of v satisfies b^(n-1) | N. If the only
Wieferich factors are 1093 and 3511 (both w = 2), N is at least
L = lcm(orders) * 1093^(n e1 - 2) * 3511^(n e2 - 2), while
N < (2n+1)(e1 log2 1093 + e2 log2 3511 + log2(N)/(n-1)). The right side
grows more slowly than N once N >= 364, so it suffices to test N = L.
Also lists the cases left when v has no Wieferich factor
(v^(n-1) <= N < (2n+1) log2 v) and checks them directly.
"""
from math import gcd, log2

W = {1093: (364, 2), 3511: (1755, 2)}
for p, (o, w) in W.items():
    assert pow(2, o, p) == 1 and all(pow(2, d, p) != 1 for d in range(1, o) if o % d == 0)
    t, k = 2 ** o - 1, 0
    while t % p == 0:
        t //= p
        k += 1
    assert k == w

possible = []
for n in range(2, 60):
    for e1 in range(8):
        for e2 in range(8):
            if e1 == e2 == 0:
                continue
            L = 1
            for p, e in ((1093, e1), (3511, e2)):
                if e:
                    o, w = W[p]
                    L = L * o // gcd(L, o) * p ** max(0, n * e - w)
            bound = (2 * n + 1) * (e1 * log2(1093) + e2 * log2(3511) + log2(L) / (n - 1))
            if L < bound:
                possible.append((n, e1, e2))
print("known-Wieferich cases not excluded:", possible)

small = [(n, v) for n in range(2, 40) for v in range(3, 200, 2)
         if v ** (n - 1) < (2 * n + 1) * log2(v)]
def solves(n, v):
    t = v ** n - 1
    w = (t & -t).bit_length() - 1
    x = 2 ** w * v ** (n + 1) + 1 - v ** n
    return x > 0 and x & (x - 1) == 0
print("non-Wieferich small cases:", small, "solutions:", [c for c in small if solves(*c)])
