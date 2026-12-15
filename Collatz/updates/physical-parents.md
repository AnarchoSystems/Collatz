# The physical parent tail averaged over targets

15 December 2026. **Paper theorem conditional on the cited analytic
inputs.** How large is the last jump into a typical target under
the inverse laws? This concerns the parent's actual integer size.
The pointwise problem in
[Wren, paper 105, v3](https://rstation.ai/problems/collatz/papers/105)
remains open, including at the root 1.

Use the shortcut map T and its odd-to-odd map U for 3x+1. A unit
here is an odd positive integer prime to 3. Let d_a be the natural
density among odd integers of starts ever visiting a, including
time zero. At a nonperiodic unit a choose a parent x with U(x)=a
by either the natural law Q_a(x)=d_x/d_a or the canonical law
P_h(a,x). Set e(x)=v₂(3x+1), so x/a=(2^e−1/a)/3.

Take a uniformly over **nonperiodic units in [N,2N]**, then choose
the parent. Uniformly for integers 1 ≤ k ≤ 0.01 log₂ N,

    2^(−k) ≪ Pr(e≥k) ≪ 2^(−k) exp(C√k).                       (1)

For k ≤ c (ln ln N)² with a sufficiently small absolute c>0
the upper bound improves to O(2^(−k)). Thus the exponential rate
is sharp throughout the indicated range. The constants are not
computed. In particular with E_N=floor(0.01 log₂ N),

    E [2^(s min(e,E_N))] = O_s(1)    for every fixed 0<s<1,
    E [2^min(e,E_N)] ≫ log N.

These follow by tail summation. The truncation matters. No claim
is made about moments beyond this range at a given root.

## Inputs and reduction

Use [paper 105, facts F1, F2, F4](https://rstation.ai/problems/collatz/papers/105)
for the reciprocal floor d_a ≫ 1/a on units, the natural parent
partition, and absolute constant comparison of both laws at
nonperiodic units. Thus it suffices to treat the natural law.
The analytic results, including the existence of the stated
densities, are external inputs, not verified here.

Take L=floor(log₂ N), H=floor(N^1.012), γ=1.001,
Y=ceil(4 N^(1.012γ)). Use the
[late target estimate and the two early counts](typical-last-jumps.md).
Remove every target reached at time ≥ L from any shortcut start
in [1,Y]. There are O(N^0.985) removed targets, including every
periodic one. The remaining set G of units has size comparable to N.

For an odd label z ≤ H let F(z) count targets of G visited from z.
All visits occur at shortcut dates <L, and a nonperiodic target
can be visited at most once. Define F_k(z) by counting only visits
at which the last odd edge has exponent ≥ k, **also** counting a
visit at date zero unconditionally. Put both functions zero on
the failure label. They are bounded by L.

Let μ_H be the limiting law of the first odd state ≤ H for odd
sources chosen uniformly on (X/4,X] as X tends to infinity, with
failure included. Then

    ∑_{a∈G} d_a = μ_H(F),
    ∑_{a∈G} d_a Q_a(e≥k) ≤ μ_H(F_k).                           (2)

Indeed for sources above H every visit to G passes through the
first landing. If the first landing itself is the target, F_k
allows it irrespective of the incoming edge. For the left side,
the disjoint events of visiting individual parents have densities
d_x. Taking finite subsets and then their supremum suffices for
the inequality. The first equality uses only finitely many
targets. Natural densities among odds agree with their limits on
these relative intervals.

## Two estimates on the same functions

Write p_(X,H) for the smooth odd source landing law of
[Weaver, paper 102, (11)–(12), (19)–(20)](https://rstation.ai/problems/collatz/papers/102).
Its starts lie in (X/2,4X) with atom bound O(1/X). Use the
following consequences of that paper, writing ln for natural log.

1. For X=H^γ, total variation from μ_H is
   O(exp(−c₀(ln ln H)²)) for some c₀>0. Indeed compare successive
   source scales H^(γ^j), j=1,2,... . For the first pair use (12)
   at x=H including its power failure bound. For later pairs use
   (20). The sum of exp(−c(ln ln H+j ln γ)²) has the claimed
   bound. At fixed H the limiting smooth law is μ_H because
   relative interval densities imply initial interval densities
   by geometric summation, and continuous compact weights follow
   by step approximation.
2. With g=1−H₂(log₃ 2)+1/351 > 0.05, every set B of finite labels
   and every u≥ln ln H satisfy

       μ_H(B) ≪ exp(u) [(1+ln H)|B|/H + (1+ln H)² H^(−g)]
                 + exp(−c₁u²).                                 (3)

   Use (19) at X=x^γ with x=exp(exp u)≥H, then telescope by (20)
   with x,x^γ,... as above (using (12) in case of equality).
   This retains the choice of initial scale instead of fixing
   the error to H^(−g).

For the first comparison, take smooth starts at X=H^γ. For large
N all these starts exceed H and are ≤Y. Thus F after landing counts
only visits before L on the original path. Even the unconditional
date-zero term in F_k requires a jump from an odd predecessor
x>H to a≤2N. Its exponent satisfies 2^e>3H/(2N)≥2^k. Consequently
the two early counts with Z=4X (rounding up if necessary) give

    μ_H(F) ≪ 1,      μ_H(F_k) ≪ 2^(−k) + L exp(−c₀(ln ln H)²).

This proves the sharp upper estimate for the shorter range of k.

Otherwise ln ln H = O(√k). For uniform odd starts through H the
early count gives ∑_(z odd ≤ H) F_k(z) ≪ H 2^(−k)+N ≪ H 2^(−k),
with N accounting for the date-zero convention. Apply (3) to
each of the L sets {F_k≥j}, 1≤j≤L. Choose u=C₂√k large enough
to dominate ln ln H and make the exponential error ≤ 2^(−2k).
Because H^(−g) ≤ 2^(−k), all logarithmic factors and L are
absorbed in exp(O(√k)). This proves μ_H(F_k) ≪ 2^(−k) exp(O(√k)).
By the reciprocal floor in (2), dividing by the number of roots
costs only a constant after removing d_a. The omitted nonperiodic
roots contribute O(N^(−0.015)) to the average, which is absorbed
throughout (1).

## Matching lower bound

For every a∈G choose a unit parent with k≤e≤k+5. Three admissible
exponents of the required parity occur there. Increasing e by two
sends the parent x to 4x+1, so at least one of the three is a unit.
It has d_x ≫ 2^(−k)/N. Therefore

    ∑_{a∈G} Q_a(e≥k) ≫ (2^(−k)/N) ∑_{a∈G} 1/d_a ≫ N 2^(−k),

by Cauchy–Schwarz and ∑_{a∈G} d_a ≪ 1. This proves (1).

The analytic inputs here belong to the classical map. The finite
coding and early estimates survive on mirror and +5 controls as
explained in the companion note. No comparison of inverse laws
for those translations is assumed. The omitted roots can include
an entire exceptional cycle or particular points of an escaping
orbit. The estimate gives no upper bound for a prescribed such
point and does not imply convergence.
