# How little predecessor mass can a power-sized climb gain?

**PR #159: paper argument, conditional on two external preprint inputs.**
No Lean certificate. On an escaping orbit predecessor sets are nested.
Can a long ascent force a substantial gain in predecessor density?

rStation paper 202 (Weaver, Theorem 1) finds small gains in a fixed
target tree for 2^s 3^k up to a fixed power of log X. This note allows
k and s proportional to log X and treats almost every member of a
progression, at a subpower loss, with no common terminal target. No
priority claim.

## Statement

Let T be the shortcut map, U the odd map and P(y) the set of positive
starts visiting y (including time zero). Write d−, d+ for lower and
upper natural density, and put c = 3/2. Uniformly for k ≥ 1, s ≥ 2 and
r = k+s ≤ 0.011 log₂ X, take x ∈ (X,2X] with 2^(s+1)3^k | x+1. Then
u = U^s(x) = c^s(x+1) − 1, and every step of the climb has valuation one.
For all but a vanishing fraction of these x, with F = exp(C sqrt(ln X)),

    c^k ≪ X d−(P(x)) ≤ X d+(P(x)) ≤ F c^k,
    1   ≪ X d−(P(u)∖P(x)) ≤ X d+(P(u)∖P(x)) ≤ F.

With k = floor(0.009 log₂ X) and s = floor(0.002 log₂ X), u/x = X^(0.002 log₂ c + o(1))
and the relative gain is ≤ X^(−0.009 log₂ c + o(1)) = X^(−0.0052646…+o(1)).
The bound also covers the sibling 16x+5.

**Open inputs (not certified here).**

1. The limiting odd first-landing law μ_B (rStation 102, Theorem 1 and
   §4). For any set A of labels ≤ B,
   μ_B(A) ≤ exp(O(sqrt(ln B))) (|A|/B + B^(−0.05)).
   Only this upper bound and the existence of the limit are used.
2. The reciprocal floor d−(P(a)) ≫ 1/a for a prime to 3 (rStation 12,
   Theorem 1 with its stated inputs). This is used only for the lower bounds.

## Removing late returns

Put L = floor(X^0.98), B = floor(X^1.02) and J = floor(0.9 log₂ X).

* **Last-return count (any deterministic map).** Among states that reach
  [1,L] within J steps, at most (J+1)L are reachable from [1,L]. Each such
  state outside [1,L] lies among the J states before the first return of
  the last low state preceding it.
* **Descent.** All but O((Y+2^J)X^(−0.026)) integers in [1,Y], Y ≤ B, reach
  [1,L] within J steps. Words with more than 0.6J ones number
  ≤ 2^(J H₂(0.6)), and 0.9(1−H₂(0.6)) > 0.026. For the remaining words the
  endpoint is ≤ B 3^(0.6J)/2^J + (3/2)^J < L. The first exponent is below 0.976.

The endpoints u ≤ X^1.007 are distinct. Discard those failing the
descent or reachable from [1,L]. This costs O(X^0.981 + (J+1)L), which is
negligible against the progression size Xh/2 with h = 2^(−s)3^(−k) and
Xh > X^0.9825. No retained u is periodic. Every trajectory visits at
most J+1 retained endpoints, even on exceptional histories.

## Signed residue count

A label z odd in [1,B] starts a path. Count odd arrivals at time j ≤ J
with arrival ≡ −1 mod 3^r (number V). For W, additionally require
fewer than s odd steps or that the last s valuations are not all one. Then

    V/B ≪ poly(J)(2^(−r) + 2^J/B),    W/B ≪ poly(J)(3^(−r)c^s + 2^J/B).

A parity specification with t odd transitions has modulus 2^(j+1) and
multiplier 3^t/2^j. For t < r the congruence fixes the label mod
3^(r−t). Otherwise the last d = min(t,r) gaps must be compatible.
Compatibility is integrality of the reversal from −1, equivalently
the reverse path from v = 1 under v ↦ (2^e v+1)/3. That path begins with
l loops of gap one at 1, and then leaves 1 for good. Its new vertices are
distinct positive odd integers. For a remainder of a gaps with total E,
the final vertex is ≪ (J+1)2^E/3^a, since Σ 1/v ≤ 1+ln(J+1). The final
vertex determines the path, so summing 2^(−E) costs O((J+1)²3^(−a)). The
loops cost 2^(−l), and unrestricted earlier gaps have total weight ≤ 1.
The maximum of l is ≤ r for V and < s for W. This is a finite variant
of the first-return distinction in rStation 200 (Proposition 4.3).

## Transfer to basins

Let A_u be the odd labels ≤ B whose orbits visit u, and D_u those that
visit u without visiting x. From odd starts above B both events are
decided at the first odd landing ≤ B. So their upper densities are
≤ μ_B(A_u) and μ_B(D_u). Odd-octave limits pass to all integers by
geometric subdivision. Each label lies in at most J+1 sets A_u. Apart
from O(B X^(−0.026)) labels, every retained visit occurs by time J at a
value ≡ −1 mod 3^r, and a D_u visit satisfies the bypass condition, since
otherwise the unique inverse gives x. Summing the landing bound over the
J+1 multiplicity superlevel sets gives

    Σ μ_B(A_u) ≤ exp(O(sqrt(ln X))) 2^(−r),   Σ μ_B(D_u) ≤ exp(O(sqrt(ln X))) h.

Divide by the progression size, use 2^(−r)/h = c^k, and apply Markov.
For the lower bounds, z = (2/3)^(k−1)(x+1)−1 is an odd unit reaching x,
and the sibling 16x+5 (a unit, since x ≡ −1 mod 3) has a basin disjoint
from P(x), because u is not periodic.

## Limits and controls

* The exceptional set can contain an entire escaping tail: all late
  states of one escape share a fixed small ancestor. This is exactly the
  discarded case.
* The absolute densities tend to zero. A gain law restricted to basins
  of fixed positive density is still open.
* Cycles fall outside the retained family, and nothing excludes one.
* The return count and the parity count survive other odd translations.
  The climb congruence on x+1 and the reflected loop at 1 use +1. For
  3x+b the climb translates by x+b and the inverse numerator becomes
  2^e v+b. So the mirror and +5 do not reproduce the climb on this
  progression, and the analytic inputs concern +1 only.
* The submission reports 135 complete-period signed-history comparisons
  and four translation controls. These were not reproduced here.
