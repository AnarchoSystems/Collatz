# Cyclic differences of prime-power hits (#24)

**Scope.** Paper argument for cycles. The accompanying Lean source targets
the counting and valuation inequalities with explicit hypotheses. It does
not derive those hypotheses from a cycle or formalize the composite case.

Index the positive odd phases X by Z/m, m ≥ 2. Assume jumps
2^a_i X_(i+1) = 3 X_i + b for one fixed nonzero signed b, and
gcd(X_i,|b|) = 1 for every i. Consecutive phases are then coprime.
Write P = (product X_i)/lcm(X_i). For each directed gap 0 < d < m put

* G(i,d) = gcd(X_i,X_(i+d)), H_d = lcm_i G(i,d),
* B_d = lcm_i C(i,d), using the unsigned correction of the d jumps
  from i, including rotations across the end of the period.

The [chain identity](PRIME_REUSE.md) gives G(i,d) | b C(i,d), hence
H_d | B_d. Reversing the pair gives H_d = H_(m-d), so H_d divides
gcd(B_d,B_(m-d)). This last gcd can be much smaller than either
correction bound.

## Prime period

Fix p and let S_e be the positions hit by p^(e+1), for e from zero
through the largest valuation minus one. For each nonempty S = S_e,
the level contributes |S|-1 to v_p(P). It contributes one to v_p(H_d)
exactly for d in D = S-S, excluding zero.

Since consecutive positions cannot both be hit, 1 is missing from D.
For prime m, Cauchy–Davenport thus gives |D| ≥ 2|S|-1 (the alternative
|D| = m is impossible). For odd m the nonzero differences come in
opposite pairs. At least |S|-1 representatives d in 1..(m-1)/2 are
therefore hit. Summing over levels gives

    P | product_{1 ≤ d ≤ (m-1)/2} H_d
      | product_{1 ≤ d ≤ (m-1)/2} gcd(B_d,B_(m-d)).
    P² | product_{1 ≤ d < m} H_d | product_{1 ≤ d < m} B_d.

For m = 2 every S is a singleton, so P = 1. In CyclicDifferences.lean,
R e covers nonzero differences up to sign, G is the representative set
and f,g are the two directed valuations. The hypothesis paid says the
power divides both bounds. The choice f = g = v_p(H_d) also works.

## What breaks for composite periods

Let K be the stabilizer of D, h = |K|, t the number of K-cosets meeting
S and δ = th - |S|. By [Kneser's addition theorem](https://arxiv.org/abs/1303.3539),
|D| ≥ (2t-1)h. It is a multiple of h. The shortfall in this layer is

    2(|S|-1) - (|D|-1) = 2|S| - 1 - |D|.

It is positive exactly when |D| = (2t-1)h and 2δ < h-1. Thus a
deficient set need not fill its cosets completely. A layer deficit
alone does not imply failure after summation over e.

**A repair using only divisor gaps (paper argument).** For any m,

    P² | (product_{0<d<m} H_d)
         · product_{d|m, 1<d<m} ((product_i G(i,d)) / H_d).

Indeed, in a deficient layer K is nontrivial and proper since D misses
1. The gap d = m/h generates K. In the t occupied cosets at least
th - 2δ ordered pairs at this gap survive, as each missing point can
destroy at most two pairs. The extra quotient at d contributes the
number of surviving pairs minus one at this level. That is at least
th - 2δ - 1 ≥ h - 1 - 2δ, the whole deficit. Each level chooses just
one gap and the other quotient contributions are nonnegative. Now sum
over levels and apply the result at every prime. In particular only
proper divisor lengths need the more expensive multiplicity count.

## Finite checks and limitations

For b = 47 the cycle (65,121,205,331) has exponents (1,1,1,4).
Here P = 5, B = (1,95,79477), H = (1,5,1). The extra quotient at
gap 2 is 5, precisely the missing factor. The mirror cycle (5,7)
and the +5 cycle (19,31,49) have P = 1. The +5 fixed phase 5 violates
primitivity. The proof uses no sign distinction and cannot separate
+1 from these controls.

For each word in {1,2,3,4}^m set D0 = 2^sum(a)-3^m,
g = gcd(D0,C(0,m)), b = D0/g, X_i = C(i,m)/g. Keep distinct phases
all above 1 and count rotations separately. Direct integer enumeration
gave these failures of divisibility by P².

| m | words retained | product H | product B | repaired product |
|---|---:|---:|---:|---:|
| 3 | 60 | 0 | 0 | 0 |
| 4 | 240 | 80 | 80 | 0 |
| 5 | 1020 | 0 | 0 | 0 |
| 6 | 4020 | 1278 | 936 | 0 |
| 7 | 16380 | 0 | 0 | 0 |

The repaired layer inequality also held for all 39,580 nonempty
subsets with no cyclic neighbors for 2 ≤ m ≤ 20. These are finite
computations. [R26](../obstructions/DyadicGap.md) allows abstract
pairwise gcd data. Here rotations of the same word jointly constrain
the available factors, complementing the local reuse bounds of #14.
An escape window lacks the cyclic wraparound that pays both directions.
No bound forcing descent, excluding cycles or proving escape follows.
