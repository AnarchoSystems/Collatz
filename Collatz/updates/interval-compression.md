# Interval compression with exponent 0.947

**Paper proof (PR #189).** The exponent and clock are explicit, but the
constants and onset are ineffective. No Lean. Here I checked the final
numerical inequality and the clock arithmetic of §5. The submission's
finite correction checks (even lengths ≤ 18, q = 1, −1, 5) were not
reproduced.

Logs are binary, T is the shortcut map and A_j counts the odd steps
before j.

## Statement

Let I be any interval of M ≥ 2 consecutive positive integers, and n the
least even integer ≥ log M.

1. At t = 10000n the labelled image {(T^t x, A_t x) : x ∈ I} has size
   O(M^0.947).
2. Every orbit visits O(M^0.947) distinct states of I. Hence
   Σ x^(−s) over the distinct states of any orbit is uniformly bounded for
   each s > 0.947.
3. Only O(M^0.947) starts in I fail to fall below half their value by
   time 3n/2.

No limiting parity law, ergodicity or location bound is used. Item 2
strengthens the exponent θ = H₂(log₃2) = 0.94995… of
[logarithmic-digits](logarithmic-digits.md) (#166) for q = 1. Weaver,
rStation paper 28, Theorem A and §8 (manuscript), gives an unspecified
exponent below θ at a squared logarithmic clock. This proof adapts that
recursion. It adds conditional copies from
[entropy-gap](entropy-gap.md) (#188), early recursion at a multiplier
drop, and charging of the decoding loss to odd-count excess.

## 1. Retained starts

Work on an interval of length 2^n. Put m = n/2, λ = log 3, α = 1/λ,
τ = 1/8000 and θ = H₂(α). A start is **retained** if

    A_j ≥ αj − τn     for 0 ≤ j ≤ 3m.                              (1)

Claim: there are O(2^(0.947n)) retained starts. The numerical margin in
§4 absorbs the O(n²) classes of (A_m, A_n). Sample uniformly from a
large class. X and Y are the first two m-bit blocks, which fix the start,
and Z = T^n(x) mod 2^m. With B binary entropy, put

    x = (A_m − αm)/n,  e = (A_n − αn)/n  (both ≥ −τ),
    s = −B'(α),  G(u) = B(2u(1−u)),  g = −G'(α),
    k_X = (mθ − snx − H(X))/n,  k_Y = (mθ − sn(e−x) − H(Y))/n,
    i = I(X;Y)/n,  d = θ − H(X,Y)/n.

Then

    d = se + k_X + k_Y + i ≤ 0.003 + o(1),
    k_X ≥ 5.76x²,  k_Y ≥ 5.76(e−x)²,  H(Z) ≤ mθ + sn(e+τ),       (2)

by the tangent bound, B'' ≤ −4/ln 2 and Cauchy. The third block has
≥ αm − (e+τ)n ones by (1).

## 2. Decoding loss

Use [SUnitSeparation](../Shared/SUnitSeparation.md) with p = m. By (1),
log max(1, C(X)) ≤ m + λ(x+τ)n + O(log n) and
log max(1, C(Y)) ≤ m + λ(e+τ)n + O(log n). Draw X' independently given Y,
with endpoint residue Z', and put Q = (C(X) − C(X')) mod 2^m. Since
λr = m + λxn for X and λr = n + λen > m for Y, packing gives

    H(Q|Z,Z') ≤ λ(x+2τ)n + o(n),   H(Y|Z,X) ≤ λ(e+τ)n + o(n).      (3)

## 3. Conditional copy

For independent bits with parameters u and v, the XOR entropy is
≥ (G(u)+G(v))/2. The function 1 − B((1−z)/2) is a series in z² with
positive coefficients; apply AM–GM termwise. Conditioning on Y and both
prefixes fixes the borrow, so H(Q|Y) ≥ Σ E G(u_j). G − 3B is convex,
because G''/B'' ≤ 2 + 2e^(−2) < 3. Its tangent at α gives

    H(Q|Y) ≥ mG(α) − gnx − 3n(k_X + i).                            (4)

Also H(Y|X,X') ≥ H(Y) − 2ni and
2H(Z) ≥ H(Q|Y) − H(Q|Z,Z') + H(Y|X,X') − H(Y|Z,X).

## 4. Numerical contradiction (checked here)

From (2)–(4),

    (G(α)−θ)/2 ≤ (λ+g−s)x + (λ+3s)e + 3k_X + k_Y + 5i + (3λ+2s)τ + o(1).

Substitute 5.75(k_X + k_Y + i) = 5.75(d − se), drop −0.75i and complete the
squares. The right side is at most

    5.75·0.003 + 0.38²/(11·5.76) + 0.545²/(19·5.76) + 6.31/8000
      ≈ 0.01725 + 0.00228 + 0.00271 + 0.00079 < 0.02304,

while the left side is > 0.02332. Enclosures: λ ∈ (1.58496, 1.58497),
θ ∈ (0.949955, 0.949956), G(α) ∈ (0.996605, 0.996606),
s ∈ (0.77358, 0.77359), g ∈ (0.10378, 0.10379). Also
d ≤ θ − 0.947 < 0.003.

## 5. Interval recursion

Group non-retained starts by the first failure j ≤ 3m of (1) and by
a = A_j. Each group's endpoints lie in an interval of length
≤ 2^((1−λτ)n) + 2^(1.5(λ−1)n). Cover it by 2^l integers, with l the least
even integer ≥ (1−λτ)n + 2. Since 10000λτ > 1.5, j + 10000l ≤ 10000n.
Strong induction on even n then closes with O(n²) groups at cost
K·2^(0.947l) each. Padding by deterministic steps does not increase
cardinality.

**Single orbit.** T^t is injective on distinct states, apart from at most
the last t transient states before a cycle. **Halving.** A start u > n²
that stays ≥ u/2 through 3m has correction O(n/u). So λA_j − j ≥ −1 − o(1),
which implies (1).

## Controls and open questions

* **Mirror and +5.** C gets a fixed odd factor and triangularity holds.
  Both pass, and no map is separated.
* **Cycles and escape.** Both are covered by the visit count (primitive
  cycles, escaping orbits). There is no descent for every start and no
  sign test. Nothing is excluded.
* **Open.** An effective onset. Push the exponent below 0.947, or shorten
  the clock 10000n.
