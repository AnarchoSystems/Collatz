# One shrinking rule and one denominator prime

Paper results for [R12](COMPUTABILITY.md#one-contraction-prime).
No Lean verification is claimed here.

There are two different restrictions one can put on a residue map.

* **Size.** Only halving can decrease the integer. All other branches
  are expanding quadratics or halt by fixing their input.
* **Denominators.** All branch polynomials, expressed in the original
  register x, have coefficients in Z[1/2]. One can impose a still
  stronger restriction by requiring the modulus to be a power of two.

The size restriction permits universal computation. In fact every
nonhalting return to an odd register in the construction below strictly
increases it. The example uses other denominator primes and therefore
leaves the denominator question open. That distinction matters for
[OnePrime.lean](OnePrime.lean), which restricts the denominators of
multiplicative updates.

## A quadratic simulation with exactly one halving per instruction

Take a two-counter machine with Q ≥ 1 states indexed by 0 ≤ q < Q.
Allow increments, zero tests with decrement on the
positive branch, and halt. These suffice for universality, as in
[Universal.lean](Universal.lean). See also Dudenhefner,
[Certified Decision Procedures for Two-Counter Machines](https://doi.org/10.4230/LIPIcs.FSCD.2022.16),
for the instruction-set distinction and halting problem.

Set M = 2Q. Decode every positive odd x uniquely as

    x = M(K−1) + 2q + 1,      K ≥ 1.
    counters = (v₃(K), v₅(K)).

The subtraction of one lets K be strictly positive even on the first
residue representatives. Encode an initial pair (a,b) using K = 3^a 5^b.
In later states any extra factor coprime to 15 is allowed.

Define T(2x) = x. At an odd halt state put T(x) = x. Otherwise read
the instruction and its zero test from q and K mod 15. Let t be the
next state. Let U equal 3K or 5K for an increment, K on a zero branch,
and K/3 or K/5 for a positive decrement, according to the counter.
Set

    K' = U (1 + 15K),
    Y  = M(K'−1) + 2t + 1,
    T(x) = 2Y.

The new factor is coprime to both register primes. Therefore the
valuations update exactly as required, regardless of earlier extra
factors. Since Y is odd, T(T(x)) = Y and exactly one halving occurs.
Moreover U ≥ K/5 and 1+15K ≥ 16, so K' > K and Y > x even when the
state number decreases. The extra factor is never stripped. Its purpose
is to make the quadratic update grow while preserving the decoded data.

**Residue-polynomial check.** Use modulus 15M. On an odd class write
x = 15M j + M(r−1) + 2q+1 with 1 ≤ r ≤ 15. Then K = 15j+r.
The class fixes q and both zero tests. In a decrement by l ∈ {3,5},
l divides r, so U = (15/l)j + r/l has integer coefficients. In all
other cases U is integral affine as well. The formula for T is quadratic
in j with positive leading coefficient and nonnegative integer
coefficients (including its constant term). The even classes give
integral affine polynomials because 15M is even. This covers every
natural input, including zero.

**Consequence.** Every machine step corresponds to two register steps
until halt. A halting run reaches a positive fixed point. On a
nonhalting run the odd subsequence increases strictly and the intervening
even states are twice the next odd state. Thus even a machine loop
produces an escaping orbit. For encoded inputs, eventual periodicity is
equivalent to halting, not to periodicity of the simulated machine.
This gives undecidability of eventual periodicity and reachability of
the positive fixed-point set for an appropriately chosen universal
machine. No claim about reaching a single fixed integer follows from
this simulation.

**Where the extra primes enter.** On a decrement by 3 the polynomial
K' = 5K² + K/3 contains division by 3. Written in x on the class with
tag s = 2q+1, the coefficient of x in T is 20(1−s/M)+2/3.
For example choose Q a power of two by padding the control with unused
halt states. The denominator 3 then survives. The decrement by 5
similarly has coefficient 12(1−s/M)+2/5. A restriction on the size of
the update cannot detect either operation. The example does not give
universality for modulus 2 or for a single quadratic used on all odds.

## A cost bound under a fixed polynomial encoding

I get a partial obstruction that tolerates repeated roots, affine steps,
counter-dependent branch choices and actual valuation stripping. It applies to
a fixed encoding at a returning control state, not arbitrary simulations.

Fix a prime p and a rational polynomial F(X,Y) encoding (a,b) by the positive
p-unit F(p^a,p^b) for sufficiently large a,b. Suppose its exponent vectors
span rank two. Rank two is necessary for injection on the whole high quadrant,
since rank one encodes only one linear combination. The constant term is
nonzero by the unit condition.

One paid step applies one of finitely many fixed rational polynomials Q to the
register and then strips **all** factors of p for free. Residue polynomial
branches fit by absorbing the class substitution into Q. Consider incrementing
coordinate j and returning to the same F. Put the j-th counter at N² and the
other at N.

**Claim.** If the nonconstant terms of F have different exponents in
coordinate j, this increment requires Ω(log N) paid steps as N grows (or is
unreachable). At least one coordinate meets that condition. Even when the
exponents are equal, a short return of this kind can use only affine branches.

### Proof

Order exponent pairs lexicographically with j first. Symbolically track
Laurent polynomials H starting at F. Given the actual branch Q at a step,
write L = Q(H). If γ is its least exponent vector and c the corresponding
coefficient, normalize by dividing L by the monomial of exponent γ and the
scalar p^v_p(c). This makes the least exponent zero. A zero or constant
intermediate cannot yield the desired final identity.

Why this symbolic operation is valid even for a varying branch itinerary:
throughout k steps all exponent coordinates in absolute value and the
logarithm of the maximum of a common positive denominator and the sum of
absolute integer numerators are bounded by C^(k+1), for some fixed C > 1. In
detail, substituting into one fixed Q multiplies the exponent bound by at most
its degree, and raises the denominator and numerator norm (both taken at least
one) to at most that power times a fixed constant. Translating exponents costs
at most another factor two. Clearing the scalar p-valuation costs at most the
current numerator norm or denominator as a factor. Enlarge C to cover the
final subtraction of the target as well.

For k ≤ ε log N with ε small these bounds are o(N). At (N²,N) in the ordered
coordinates distinct exponent pairs evaluate to powers of p whose exponents
are in lexicographic order and differ by at least N. Coefficient valuations
are o(N), so the least term uniquely determines the valuation. Thus
normalization computes the actual stripping. If an intermediate becomes
constant its descendants remain constant. The same unique-minimum argument
applied to the difference from the target proves that numerical success forces
a Laurent polynomial identity H_final = F(...,p X_j,...).

Exponent span cannot increase at any step, even with the monomial translation,
since γ belongs to the old span. Hence every intermediate has rank two. Let α
> β > 0 be its two greatest exponent vectors, with coefficient ratio r =
second / first. For Q of degree d, the top pair before normalization is dα and
(d−1)α+β. Even the second lies above (d−1)α, so lower powers of H in Q cannot
interfere. The difference α−β survives and r becomes d r. Normalizing changes
neither quantity.

Consequently the product of the branch degrees equals p^(β_j−α_j) ≤ 1, using
the initial pair at F and the target identity. Every branch is affine. An
affine step can only lower the greatest exponent lexicographically, by
subtracting its nonnegative least exponent. Since the final greatest exponent
is unchanged, every such translation was zero. The result is therefore A F + B
for constants A,B. Comparing coefficients now forces every nonconstant
monomial to have the same j-th exponent. This proves the claim.

### Checks and boundary

F = 1+X+XY is injective on positive counters. At p=2 the first increment is
indeed possible by 2x−1, while the second is obstructed. For X=2^N, Y=2^(N²),
N=3..12, I tested the second increment after each of 1..4 odd updates on each
of the 119 quadratics from the repo sweep. Zero hits in 4,760 comparisons.
Also zero in 120 comparisons for k², (k+1)², (2k−1)² on x=2k+1, and 120 for
the odd updates of 3x+1, 3x−1 and 3x+5. The rank-one family 1+XY does permit a
nonlinear increment with k(4k+1). These finite checks are controls only.

This cost bound does not decide the denominator version of Q1′. Unbounded
simulation overhead, a different encoding, or control graphs without both
increment returns could evade it. It makes no claim about Collatz cycles or
escape.

## Reproducible finite checks of the simulator

The following Python checks all state pairs for Q = 4, five updates,
the first 100 representatives per payload residue, and 23,520 valuation
updates with six choices of extra factor. These are arithmetic controls
for the formulas, not a proof of universality.

```python
from itertools import product
Q, M = 4, 8
def val(k, p):
    n = 0
    while k % p == 0:
        k //= p
        n += 1
    return n

def update(k, instr):
    if instr == 0:
        return k
    if instr > 0:
        return instr*k
    return k//(-instr) if k % (-instr) == 0 else k

count = 0
for q, t, instr in product(range(Q), range(Q), (0, 3, 5, -3, -5)):
    def branch(k):
        return 2*(M*(update(k, instr)*(1+15*k)-1) + 2*t+1)
    for r in range(1,16):
        y0,y1,y2 = (branch(15*j+r) for j in range(3))
        A = (y2-2*y1+y0)//2
        B = y1-y0-A
        assert A>0 and B>0 and y0>0
        for j in range(100):
            k = 15*j+r
            y = branch(k)
            assert y == A*j*j + B*j + y0
            assert y//2 > M*(k-1)+2*q+1
    for a,b,u in product(range(7), range(7), (1, 2, 7, 11, 49, 121)):
        k = 3**a * 5**b * u
        x = M*(k-1)+2*q+1
        y = branch(k)
        assert y//2 > x and y % 4 == 2 and y//2 % M == 2*t+1
        K = (y//2)//M + 1
        for p,e in [(3,a),(5,b)]:
            assert val(K,p) == max(0,e+(instr==p)-(instr==-p))
        count += 1
print(count)
```
