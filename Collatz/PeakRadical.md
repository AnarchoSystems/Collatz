# Counting primes before an odd peak

For [issue 29](https://github.com/AnarchoSystems/Collatz/issues/29), consider
positive odd phases with 2^aᵢ Xᵢ₊₁ = 3Xᵢ + 1 and aᵢ ≥ 1. Take
M = X_N > 1 maximal over indices 0 through N. Let r count the distinct
prime factors of these N+1 values, including the endpoint.

Under `Diophantine.ABC 1 B`, the checked bound is N ≤ 16r whenever
9^N ≤ M and (36B · 2^N)² ≤ M. The extra information beyond the
[abstract gcd model](../obstructions/DyadicGap.md) is a lower bound
on the product of squarefree radicals. The model constrains sizes
and pairwise gcds and imposes no such lower bound.

[PeakRadical.lean](../optional/sieve/Sieve/PeakRadical.lean) imports
only Collatz.ABC and uses Std. Its declarations are in
`Collatz.PeakRadical`. The [Sieve audit](../optional/sieve/Audit.lean)
includes the finite estimate and the two applications.

## What is checked

`Chain X T N` takes the positive values and cumulative times as input.
It asks only for strictly increasing times and the jump equations
with aᵢ = T(i+1) − T(i). Thus the result applies even without requiring
the values to be odd. Passing from a shortcut trajectory to its odd
phases by grouping the halvings is informal.

For a list S of primes let Rᵢ be the product over p in S of gcd(p,Xᵢ).
For distinct primes covering the window this is exactly rad(Xᵢ).
`Simple` requires each entry to have no divisors except 1 and itself.
`Covers` requires Xᵢ to divide some power of Rᵢ. By
`covers_of_product` it suffices that Xᵢ divide some power of the
product of S. These formulations permit repeated entries, which only
weaken the count. Taking each prime once gives the stated r by ordinary
factorization. The Lean conclusion counts list entries.

* **Unconditional upper bound.** For i < j and d = T(j) − T(i),
  the correction C in 2^d Xⱼ = 3^(j−i) Xᵢ + C satisfies
  0 < C ≤ 3^d − 2^d. A further jump of length a replaces C by
  3C + 2^d, and 2^a + 1 ≤ 3^a propagates the bound.
  Thus a common prime is at most 3^d (`hit_gap)). For a fixed prime,
  the gaps between consecutive hits have total length at most
  L = T(N) − T(0). Its last occurrence costs at most M. Consequently
  A = ∏ Rᵢ over the closed window is at most (3^L M)^r (`upper`).
  Since 3Xᵢ + 1 ≤ 4Xᵢ, telescoping gives 2^L M ≤ 4^N X₀ ≤ 4^N M.
  Hence L ≤ 2N and A ≤ M^(2r).
* **Conditional lower bound.** Each jump at most doubles, so M ≤ 2^N Xᵢ.
  Apply [powers_supported](ABC.lean) to 3Xᵢ + 1 with q = 1.
  The result is 3Xᵢ + 1 ≤ 36B (Rᵢ Rᵢ₊₁)². Squaring the resulting
  M ≤ 36B · 2^N (Rᵢ Rᵢ₊₁)² and cancelling M gives
  M ≤ (Rᵢ Rᵢ₊₁)⁴. Multiplying over all jumps yields M^N ≤ A⁸
  (`lower`). Both endpoints occur only once in the pair product.
  Comparing powers of M proves `peak_count`.

## Cycles and escape

* `cycle_count` assumes a positive period t of X and a maximum in one
  period. Moving the maximum forward N whole laps supplies the preceding
  N jumps even if N > t. A list covering one period still suffices.
* `record_count` uses 2^N X₀ ≤ M at a prefix maximum. Growth by at
  most two forces the index to be at least N. `escape_count` proves
  that an unbounded chain has a record prefix forcing N ≤ 16r for
  every requested N. This only uses unboundedness.

On paper choose N = ⌊log₉ M⌋. If 2^N ≥ (36B)² then
(36B · 2^N)² ≤ 8^N ≤ M. At records, X₀ ≤ 2^N also suffices for
the start condition. Thus for fixed B (and fixed start on escape)
all sufficiently high such peaks satisfy **M < 9^(16r+1)**.

## Comparison

[R23](MOVING.md#whole-cycle-prime-supply) under the same abc hypothesis
forces at least n primes and product at least (R+1)^n for R positive
and minimum m > exclusiveCost B (2n+1) R, where
exclusiveCost B k R = 2^k B (6D · 3^k · D)² and D = R (3^k)^(k+1).
This gives order √(log m) primes for fixed B and R and also controls
exclusive factors. [R26](MOVING.md#dyadic-prime-count) gives
K ≤ 4(k+2)r unconditionally at m ≥ 4^K for K = 2^k.
[PeakSupport](PeakSupport.md) gives that inequality at an incoming
shortcut peak with the same height threshold. The present conditional
estimate removes the logarithmic loss in the count at high peaks,
with N measuring odd jumps. It gives no exclusivity. The abstract
dyadic example allows prime powers to carry the mass that abc here
requires of the radicals.

## Controls and limits

These are paper checks and integer computations. For the mirror,
the correction changes sign and its absolute size is unchanged.
Apply abc to 2^a Y + 1 = 3X with the same radical bound. The cycles
through 5 and 17 and the ordinary cycle through 1 supply no sign
separation. For +5, the correction is 5C. A common prime coprime to
5 still divides C. For the other hits the weaker p ≤ 5 · 3^d works,
including the fixed phase 5. For instance 15 → 25 has d = 1 and
p = 5. For any fixed positive odd b one can use
3X+b ≤ 36B b² (rad(X) rad(Y))² by `powers_supported`,
growth at most (3+b)/2 and 2^L ≤ (3+b)^N at a peak. The extra b
per gap costs at most b^N per prime. Increasing the exponential
height threshold therefore gives the same type of count.

For each odd start from 1 through 1999, iterate X ↦ oddPart(3X+b)
for 20 jumps. Retain every prefix of length N jumps with endpoint
at least 4^N and at least every preceding value. Count successive
hits separately within each retained prefix, including the endpoint.

| b | Windows | Successive hit pairs | Pairs with p > 3^d |
|---|---:|---:|---:|
| 1 | 1489 | 535 | 0 |
| −1 | 1485 | 512 | 0 |
| 5 | 1496 | 946 | 635 |
| 47 | 1553 | 622 | 76 |

The count does not contradict a cycle or escape with enough primes.
What could force an upper bound on the number of primes in the same
window, or force a deficit in the radical product along one orbit?
