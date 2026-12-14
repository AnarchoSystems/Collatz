# The logarithmic loss from pairwise gcd bounds

For arbitrarily large dyadic N there are positive integers z₀,…,z_{N−1}
coprime to 6, with X = z₀, satisfying

    4^N ≤ X < 125 · 4^N,
    X/2^i ≤ zᵢ ≤ 2^i X,
    gcd(zᵢ,zⱼ) ≤ 2^(j−i) for i < j,

whose union of prime supports has size Θ(N/log N). This is an informal
extremal result about the inequalities used in [R26](../Collatz/MOVING.md#dyadic-prime-count).
The integers do not have to form an orbit.

## Lower bound

Even with 3 in place of 2 in the gcd bound, fix p and put
E = maxᵢ vₚ(zᵢ). At level e ≥ 1 two occurrences of p^e are at least
e log₃ p positions apart. The total log₃ mass of p is at most

    log₃ p · Σ_{e=1}^E (1 + N/(e log₃ p)) = E log₃ p + N H_E.

Here H_E is the harmonic sum. Both E and E log₃ p are O(N) from
the upper height bound. Every zᵢ exceeds 2^N, so summing over primes
forces Ω(N/log N) primes. The same argument works if a fixed positive
fraction of positions is selected and the gcd bound holds on those pairs.

## Matching construction

Take k ≥ 1 and set

    R = 2^k,  B = max(64,R²),  H = R · 2^⌊log₂ k⌋,  N = BH.

Use H rows of width B, writing i = aB+c with 0 ≤ c < B. We have
H ≤ B and 8R ≤ B. Choose a prime B < q < 2B by Bertrand's postulate.
Reserve the first B primes greater than 3 for row zero, then a different
prime for each triple

    (row parity, slope s in [0,8R), intercept u in F_q).

All these primes can be taken below 2^B. Indeed for M = 2^B the central
binomial coefficient is at least 2^M/(M+1). The exponent of a prime p
in it is at most ⌊logₚ M⌋ by the factorial formula (each level adds
zero or one). Thus M^π(M) ≥ 2^M/(M+1), giving more than
B + 32RB + 2 primes for B ≥ 64 and R ≤ B.

**Row zero.** Let X initially be the smallest power of 5 at least 4^N.
Let y be the smallest power of 7 at least X/2. If y > 2X, multiply X
by 25. In this case 7y lies between half the new X and the new X,
since originally 2X < y < 7X/2. This gives the claimed range for X
and handles i = 1. At each position i in this row use the smallest
power of its reserved prime at least X/2^i. This recovers X at i = 0.
At i ≥ 2 the prime is at most 4^i (start at 11 and use Bertrand),
so the upper bound holds too.

**Other rows.** Give position (a,c) one available prime p per slope s,
using the triple (a mod 2, s, c−sa mod q). Its available factor is
the largest power of p at most 2^(Bw), where

    w = gcd(⌊a/2⌋−s, R).

This factor exceeds 2^(Bw/2) because its exponent is at least one
and doubling that exponent exceeds the cap. Across R consecutive
slopes the weights sum to R(1+k/2). Indeed each weight 2^j for
0 ≤ j < k occurs R/2^(j+1) times and R occurs once. The available
product therefore has base-two logarithm greater than

    (B/2) · 8R(1+k/2) = 4BR + 2BRk ≥ 4BR + 2N.

That suffices to reach X. Multiply in slope order, one copy of a prime
at a time, stopping as soon as the product reaches X. This gives
X ≤ zᵢ < 2^B X ≤ 2^i X.

**All pairs simultaneously.** Row zero shares no primes with any
other position. Within any other row, different columns have different
intercepts at each slope. Different row parities have disjoint pools.
For rows a < a′ of equal parity, two points share at most one prime,
since the two points determine a unique slope modulo q and 8R ≤ q.
If they share one, the smaller of the two weights divides both
weights (powers of two), hence divides (a′−a)/2. Consequently

    log₂ gcd(zᵢ,zⱼ) ≤ B(a′−a)/2 ≤ B(a′−a) − (B−1) ≤ j−i.

Only B + 16Rq = O(BR) primes are available. Since H > Rk/2 and
log₂ N = Θ(k), this is O(N/log N), as required.

## Scope

In [dyadic_count](../optional/sieve/Sieve/DyadicSupport.lean), write
N = 2^K (K differs from k above). The hypotheses are x > 0, c ≤ 1,
either a positive return time t with run x t = x or N ≤ t,
4^N ≤ X and 3^(KN) ≤ X^d, with X = (c+1)x+c. The conclusion is
s ≤ 2(d+2)r for the selected count on [0,N) and the prime count
on [0,t), using actual odd inputs for c = 0 or all shifted values
2·run x i+1 for c = 1. Here t = N and d = K meet the numerical
conditions, and the abstract bounds hold even selecting every position.

The construction discards the run identity. In particular it need not
satisfy 2zᵢ₊₁ = 3zᵢ+b at odd inputs. In each sample below the first
pair fails this test for b = 1, −1 and 5. All three maps retain an
affine identity, with different offsets. For an actual odd run the
common divisor divides b(3^gap−2^gap), a *fixed integer per gap*.
[R27](../Collatz/MOVING.md#prime-powers-in-an-odd-run) exploits this
extra information. A mere size bound forgets it. See also
[issue #4](https://github.com/AnarchoSystems/Collatz/issues/4).
Neither cycle closure nor the consistency of successive windows on
escape has been imposed. This obstruction excludes no orbit and gives
no upper bound on the number of primes in actual orbits.

## Reproduction

Python with SymPy. The columns are k, N, distinct primes used and
pairs tested. These small cases test the construction and all pairs.
The asymptotic saving follows from the proof above.

    1 128 256 8128
    2 512 1338 130816
    3 1024 2196 523776

```python
from math import gcd
from sympy import nextprime
for k in range(1,4):
    R = 2**k
    B = max(64, R*R)
    H = R * 2**(k.bit_length()-1)
    N = B*H
    q = int(nextprime(B))
    primes = []
    p = 3
    for _ in range(B+16*R*q):
        p = int(nextprime(p))
        primes.append(p)
    assert p < 2**B
    X = 1
    while X < 4**N:
        X *= 5
    y = 1
    while 2*y < X: y *= 7
    if y > 2*X: X *= 25
    z = []
    used = set()
    for i in range(N):
        a,c = divmod(i,B)
        if a == 0:
            p = primes[i]
            v = 1
            while v*2**i < X:
                v *= p
            used.add(p)
        else:
            v = 1
            for s in range(8*R):
                j = B + ((a%2)*8*R+s)*q + (c-s*a)%q
                p = primes[j]
                w = gcd(a//2-s,R)
                t = 1
                while t*p <= 2**(B*w):
                    t *= p
                assert t*t > 2**(B*w)
                used.add(p)
                if v*t >= X:
                    while v<X:
                        v *= p
                    break
                v *= t
            assert X <= v
        assert X <= v*2**i and v <= X*2**i and gcd(v,6)==1
        z.append(v)
    assert all(2*z[1] != 3*z[0]+b for b in (1,-1,5))
    for i,v in enumerate(z):
        for j in range(i):
            assert gcd(v,z[j]) <= 2**(i-j)
    print(k,N,len(used),N*(N-1)//2,flush=True)
```
