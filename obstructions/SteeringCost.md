# Steering from 1 modulo 4^k to 5

For each k ≥ 2 minimize the shortcut time to 5 over starts 1 + 4^k j,
j ≥ 0. Call this minimum τ(k). [Steering](HORIZON.md#every-progression)
ensures existence since 3 does not divide 5. The choice j = 0 stays
in the cycle through 1.

## Finite inequalities in Lean

[SteeringCost.lean](../optional/sieve/Sieve/SteeringCost.lean) uses
[Core](../Collatz/Core.lean) and natural numbers throughout.

* `endpoint` applies `affine` to the first 2k steps. The base orbit
  returns to 1 with k odd inputs, so the endpoint is 1 + 3^k j.
* `after_prefix` excludes every hit up to and including that endpoint
  for k ≥ 2, j ≥ 1. Once at 5 the orbit stays at most 8, whereas
  the endpoint is at least 10. The restriction matters since k = j = 1
  starts at 5.
* `suffix` uses `cycle_eq` for the remaining r steps with a odd inputs.
  A hit at 2k + r gives 5·2^r ≥ 3^a(1 + 3^k j) > 3^(a+k) j.
* `bounded_slack` cancels 3^k. If 5·2^r ≤ 3^k M then 3^a j < M.

## How many depths can meet a time budget? (paper argument)

For an integer M ≥ 1 let D(M) consist of k ≥ 2 such that
5·2^(τ(k)−2k) ≤ 3^k M. Equivalently, the excess over
2k + k log₂ 3 − log₂ 5 is at most log₂ M.

**The bound below counts exceptional depths. It gives no upper bound
on the largest one.** With F(n,R) = exp((6n)^(3n) · (R+1)),

    |D(M)| ≤ Σ_{a≥0, 3^a < M} Σ_{j=1}^{⌊(M−1)/3^a⌋} F(a+2, 4(a+2)).

Choose one minimizing witness for each depth. The finite inequalities
restrict (a,j) to the displayed ranges. For fixed (a,j), write
i₁ < … < iₐ for the zero-based odd positions of the suffix. Each
correction is multiplied by the prefix denominator and by 3 for
every later odd input. Thus

    5·2^r = 3^(a+k) j + 3^a + Σ_{h=1}^a 3^(a−h) 2^(i_h).

Divide the n = a+2 terms on the right by 5·2^r, keeping their order.
They sum to one and belong coordinatewise to G = ⟨2,3,5,j⟩ in the
positive rationals. The group G^n has rank at most 4n since the four
generators can be placed separately in each coordinate. Relations
among them can only lower this bound. All terms are positive, so no
nonempty subsum vanishes, also when a = 0 and n = 2.
[Evertse–Schlickewei–Schmidt, Theorem 1.1, equation (1.2)](https://arxiv.org/abs/math/0409604)
bounds the number of ordered solutions by F(n,4n).

The [translated-register argument](../Collatz/polymaps/TRANSLATED_VISITS.md#one-interval)
uses finiteness of ratios to isolate exact cancellations. Here the
first coordinate divided by the second is 3^k j. For fixed j it
recovers k, so distinct depths give distinct tuples. Summing proves
the count. In particular the excess tends to infinity, without a
rate from this count.

## Controls and scope

For the mirror the shortcut orbit of 1 is fixed, changing the prefix
multiplier. The suffix corrections are negative and positivity fails.
For instance the mirror takes 7 to 5 in two shortcut steps with one
odd input, giving 5·4 = 3·7 − 1. Scaling the ordinary starts and
target by 5 instead gives exactly the same times for 3x+5 on that
scaled family, since scaling by an odd number preserves parity.
The argument therefore does not isolate translation 1. It estimates
steering cost and excludes neither cycles nor escape.
