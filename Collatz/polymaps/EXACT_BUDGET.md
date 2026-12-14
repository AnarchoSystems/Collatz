# Counting exact links by their binary divisibility

[ExactBudget.lean](../../optional/sieve/Sieve/ExactBudget.lean) is a
Std proof. The motivating applications to rational tags and escape
are paper arguments in [#67](https://github.com/AnarchoSystems/Collatz/pull/67).
The module does not import them.

## Checked results

For a visit z=s+u with rational tag s and positive payload u,
take x=Du with D clearing all tag denominators. Exact links have
the form 2^e y = a x with a odd. The multiplier can change between
links. `Run x f n` uses x₀>0 and links from x_i to x_(i+1) with
positive exponents f_i for 0≤i<n. Thus the same cleared payload
is used on both sides of each interior visit.

* `link` and `chain` give the binary valuation identity in terms of
  divisibility. With F the sum of those exponents, for every k≥0

      2^(F+k) divides x₀   iff   2^k divides x_n.

* `budget` gives n≤F and 2^F ≤ x₀. By `bits`, x₀ ≤ 2^B implies F≤B.
* `no_return` excludes x_n=x₀ for n>0. Otherwise the equivalence
  forces divisibility by arbitrarily high powers of two.
* `count` handles finitely many runs. In run j let l_j be the
  link count, F_j the exponent sum and w_j the number of odd jumps
  represented. The latter is supplied separately. Given natural
  parameters and the following hypotheses

      initial payload of run j ≤ 2^(B_j)
      q l_j ≤ p (A w_j + C F_j) + r_j
      C Σ B_j ≤ A U + R

  the conclusion is

      q Σ l_j ≤ p (A (Σ w_j + U) + R) + Σ r_j.

  All sums use indices 0 through n−1 for the corresponding count n.
  Setting A=1, C=2 and R=0 recovers the example of #68. The general
  statement permits other rational weights and an additive error.

## Applications and limitations

**Escape.** In the paper application U counts odd jumps in inexact
gaps. Take B_j the least integer with 2^(B_j) at least the starting
cleared payload. This differs from the base-two log of the starting
state by O(1) for fixed tags and D. The recovery estimate in #67
bounds the sum of these logs by L U + o(U) on escape, with
L=log₂(a/2) for the single odd multiplier a≥3. Taking A/C at
least L with A,C positive allows a recovery error R. For a useful
asymptotic bound one must also control the per-run errors r_j,
the number of inexact links, and the initial visit. The cycle
inequality, recovery estimate and limiting argument are outside
this module. The finite budget alone does not exclude escape.

**Cycles.** An integer lap with every link exact and the same tag
on returning to the start would contradict `no_return`. With tag
zero the ordinary odd fixed point 1 instead repeats an inexact
link, since 4·1 ≠ 3·1 after removing the translation. No general
cycle exclusion follows.

**Controls.** For t>0, `controls` checks the affine equations for
ordinary and +5 jumps from tags 1 and 5 with payload 8t, and the
mirror from tag 1 with payload 4t. Each ends at its tag plus 6t.
The first two payloads shrink and spend two binary factors.
The mirror payload grows and spends one. These are odd states
because the tags are odd and the payloads even. The valuation
argument is map-independent. In #67 it is the sign of the correction
in the rational cycle equation on positive tags that forces
2^E>3^k for b=1 and b=5, with the reverse for b=−1. This sign
alone cannot distinguish b=1 from b=5.
