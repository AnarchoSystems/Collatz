# One correction LCM per gap

[GapLCM.lean](../optional/sieve/Sieve/GapLCM.lean) connects
[the chain identity](PRIME_REUSE.md) with the first-occurrence count in
[WavePowers](../optional/sieve/Sieve/WavePowers.lean). This note separates
the proposed Lean statements from an additional paper proof of sharpness
at 3 and from finite tests.

## Signed windows

Take positive phases X_0,...,X_n with a fixed sign and magnitude c > 0,

    2^a_i X_(i+1) = 3 X_i ± c.

For a gap d from 1 to n, put E(i,t) = sum of the first t exponents
starting at i. Define

    C(i,d) = sum_{0 <= t < d} 3^(d-1-t) 2^E(i,t),
    B_d    = lcm_{0 <= i <= n-d} C(i,d),
    G_d    = gcd(3^(n-d) X_0, c),
    L      = lcm(X_0,...,X_n).

The Lean index r for a gap is d-1. The main claim (`refined`) is

    product_i X_i divides L · product_{d=1}^n (G_d B_d).

The variant `translated` uses c^n in place of the product of G_d.
For c coprime to 3, every G_d equals gcd(X_0,c), and in particular
`primitive_window` omits all translation factors when X_0 is also
coprime to c. No assumption on parity is needed for these divisibilities.

To see the refinement, write g = gcd(X_i,X_(i+d)). The signed chain
identity gives g | c C(i,d). Also g | X_i C(i,d), so taking a gcd gives

    g | gcd(X_i,c) C(i,d).

The prefix identity shows gcd(X_i,c) divides 3^i X_0. Since i <= n-d
this common factor divides G_d. Thus every pair at gap d is covered by
G_d B_d. For each prime power p^e, its first occurrence is paid by L.
Each later occurrence has a different distance from that first one.
At a fixed d the charged levels e all have p^e dividing G_d B_d,
so their number is at most its p-adic valuation. This is precisely
`Waves.gap_product`, applied in `charge`.

## Sharpness at 3 (paper proof)

There is no slack at the prime 3, for either sign. Every C(i,d) is
a unit modulo 3 by its final summand. Write h = v_3(c), u = v_3(X_0).
For i > 0, the prefix identity gives

    v_3(X_i) = min(u+i,h)  whenever u+i differs from h.

At the single possible tie the valuation is at least h. Thus the list
of valuations is the nondecreasing list min(u+i,h) with at most one
maximum raised. This also covers u > h, when the raised entry is at
zero. Removing one maximum therefore leaves sum

    sum_{i=0}^{n-1} min(u+i,h) = sum_{d=1}^n v_3(G_d).

The maximum is exactly what L pays. In particular a coprime start
alone cannot remove the factors. For +3 the odd phases 1,3,3 have
product 9 and L=3. Here B_1=1, B_2=5 and G_1 G_2=3.

## Scope

A correction of length d uses only the first d-1 exponents. With
exponents bounded by A and at most K distinct blocks at each length,
log2 B_d is at most K times (log2 d + (d-1) max(A,log2 3)), by bounding
each summand. For fixed A,K the total is O(n²). The inequality alone
gives neither bound on the word. See #14 for the earlier prime count
versus parity complexity and [R26](MOVING.md#dyadic-prime-count) for
an unconditional estimate.

A cycle window can wrap. With r primes in the lap and maximum M,
L <= M^r since each maximal prime power occurs in a phase. Combining
the two bounds needs a window whose minimum bit height dominates
the correction cost per phase and whose maximum bit height is comparable.
On escape only the finite window maximum and prime supply are available.
Both signs have identical unsigned corrections. Neither the mirror nor
primitive +5 cycles are excluded by this bookkeeping.

## Finite controls

For each signed translation below, 1,000 odd starts through 1999 and
12 jumps per start passed the refined divisibility and equality of
3-adic valuations. The columns count failures after replacing every
G_d by 1 or by gcd(X_0,c), respectively. These are computations only.

| translation | 1 | initial gcd |
|---|---:|---:|
| +1 | 0 | 0 |
| -1 | 0 | 0 |
| +5 | 184 | 0 |
| +3 | 1000 | 667 |
| +9 | 1000 | 889 |
| +15 | 1000 | 667 |
| +27 | 1000 | 963 |
| +45 | 1000 | 889 |

```python
from math import gcd, lcm, prod

def test(x, c, n):
    X, A = [x], []
    for _ in range(n):
        t = 3*X[-1] + c
        assert t > 0
        a = (t & -t).bit_length()-1
        X.append(t >> a)
        A.append(a)
    B = [1]*n
    for i in range(n):
        C = E = 0
        for r, a in enumerate(A[i:]):
            C = 3*C + 2**E
            E += a
            B[r] = lcm(B[r], C)
    base = lcm(*X)*prod(B)
    factors = [gcd(3**(n-d)*x, abs(c)) for d in range(1, n+1)]
    assert base*prod(factors) % prod(X) == 0
    def v3(k):
        a = 0
        while k%3 == 0:
            k //= 3
            a += 1
        return a
    assert v3(base*prod(factors)) == v3(prod(X))
    return base % prod(X) != 0, base*gcd(x,abs(c))**n % prod(X) != 0

for c in (1, -1, 5, 3, 9, 15, 27, 45):
    results = [test(x, c, 12) for x in range(1, 2000, 2)]
    print(c, *map(sum, zip(*results)))
```
