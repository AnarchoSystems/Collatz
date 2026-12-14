# Local product collisions for signed odd jumps

**Paper theorem.** Consider positive odd states x₀,…,x_L with L≥1
and jumps

    2^e_i x_(i+1) = a_i x_i + b_i,    e_i ≥ 1.

Each a_i is a positive odd integer and each b_i is a signed odd
integer. Choices may vary arbitrarily. Fix an integer K≥2 bounding
all a_i and |b_i|. Put

    H(K,L) = max(8 L K^(2L+1), K^L (1+K^(L+1))^L).

If min x_i > H(K,L), then x_i x_j = x_k x_l forces equality of
the unordered index pairs, allowing squares. Thus the window has
(L+1)(L+2)/2 distinct products. Even distinctness of the states
follows. There is no bound on the division exponents, no fixed
sign and **no common prime required**. For fixed K the cutoff is
2^O(L²).

The starting point is [rStation 144, Lemma 13 and Theorem 14](https://rstation.ai/problems/collatz/papers/144).
We read the full proof of that theorem and its gap lemma. The
paper's positive-gap argument for ordinary odd jumps is the source
of the leading-factor comparison and balanced-collision strategy.
Below we change the gap lemma and allow unequal word lengths.
We do not rely on the paper's conclusions as hypotheses.

## A relative gap for signed dyadic sums

Let v be a nonzero integer, let 0=f₀<f₁<…<f_s, and let c_i be
signed odd integers. Then

    |v − Σ_(i=1)^s c_i 2^(−f_i)| ≥ |v| / Π_(i=1)^s (1+|c_i|).

Indeed r₀=v and r_i=2^(f_i−f_(i−1)) r_(i−1)−c_i give the scaled
partial differences. Every new r_i is odd, even if a sign changes.
In particular |r_i|≥1, so

    2^(f_i−f_(i−1)) |r_(i−1)| ≤ |r_i|+|c_i| ≤ (1+|c_i|)|r_i|.

Iterate and divide by 2^f_s. This explains the obstruction to
extending the paper's positivity proof by absolute values alone.
A partial difference could vanish with even coefficients, as in
1−2/2+2^(−f). The odd jump words here never generate such an
even coefficient. The relative factor |v| will cancel, so no
upper bound on the potentially large last correction is needed.

## Leading factors

Let P_i be the product of multipliers a before index i and S_i the
sum of the corresponding e. Write m=min x_i. Under the height
hypothesis,

    log x_i = log x₀ + log P_i − S_i log 2 + R_i,
    |R_i| ≤ (4/3) L K / m.

Sum log(1+b_j/(a_j x_j)) using |log(1+u)| ≤ (4/3)|u| for
|u|≤1/4, valid since m>4K. A product equality forces the
logarithm of the ratio of the two leading products to have absolute
value at most (16/3)LK/m < (2/3)K^(−2L). After clearing powers
of two, this ratio is a quotient of positive integers with at
least one side at most K^(2L). For distinct integers with smaller
one n the log gap is at least log(1+1/n) ≥ 1/(n+1), hence at
least 1/(K^(2L)+1) > (2/3)K^(−2L). The leading products agree.

Oddness separates the powers of two from the odd products. In
particular the two sums of S indices agree. Since S_i strictly
increases, pairs sharing an index must be identical. In any other
collision the outer indices are paired together. Relabel the
four positions, in time order, by their values x,y,z,w, with the
two middle positions allowed to coincide. Then xw=yz.

## A balanced collision

The word from x to y and the word from z to w have the same total
division exponent E and the same odd multiplier U by the two
leading equalities. Their lengths need not agree. Write the three
word equations as

    2^E y = U x + C_A,     2^E w = U z + C_B,
    2^F z = P x + C_M.

The third word runs from x to z, so F≥E. For any nonempty word
the correction equals the sum, over its steps, of

    (translation at step) · (product of later multipliers)
                          · 2^(sum of earlier division exponents).

In particular every correction is odd, from its first term.
The normalized correction obeys |C_M|/2^F ≤ K^L, since each
coefficient is bounded by K^L and the distinct positive denominator
exponents give a geometric sum below one.

Substitution gives x C_B=z C_A and hence

    z (2^F C_B − P C_A) = C_B C_M.

Expand P C_A/2^F by the word formula. Its denominator exponents
are distinct and positive, as every earlier sum in the first
word is below E≤F. In increasing order their coefficients are
signed odd integers of magnitude at most K^(L+1). Indeed the
later multiplier product in the first word is at most U, and
P U is the full multiplier product from x to w, at most K^L.
The signed gap with v=C_B now yields

    |C_B − P C_A/2^F| ≥ |C_B|/(1+K^(L+1))^L.

The identity bounds z by K^L(1+K^(L+1))^L, contradicting the
assumption on m. This argument uses neither equality of the
numbers of jumps in the two outer words nor equal valuations
of their multipliers at any odd prime.

## Consequences and limits

* **Cycles.** A positive cycle with l odd jumps per lap has
  minimum odd state at most H(K,l), by applying the theorem to a
  lap including its repeated start. On shorter sufficiently high
  arcs only the local product restriction follows. The
  [adversary factory](../STRATEGY.md) varies b and the lap while
  producing primitive cycles above prescribed minima. The cutoff
  depends on both parameters. Neither these examples nor cycles
  at lower heights are excluded.
* **Escape.** Along an escaping positive orbit with bounded table,
  for each fixed L every sufficiently late L-jump window is
  multiplicatively Sidon. In particular three different samples
  forming a geometric progression cannot lie in such a window.
  This does not control pairs spread over an arbitrary span, or
  decide whether any given orbit escapes.
* **Controls.** Ordinary, mirror and +5 all use a=3 with b=1,−1,5
  respectively. A prime 3 argument would already be shared by
  these rules and the factory. The proof here covers all three
  even under arbitrary switching with K=5, and allows a=1 or
  coprime slopes. It cannot single out the ordinary map.
  If zero division exponents are allowed (forcing even translations
  on those jumps), alternate 3x+2 and 3x−6. Two steps multiply
  by nine, giving samples x,9x,81x at arbitrarily large minima.
  Both translations are nonzero and the five states are distinct
  for odd x≥3.
* **Related restrictions.** [Translated visits](TRANSLATED_VISITS.md)
  concerns bounded gaps and fixed finite-rank groups with additive
  tags. No fixed group is needed for the unshifted product test.
  The [exclusive-prime estimates](../MOVING.md#exclusive-primes-in-arbitrary-windows)
  ask for primes absent from all other states. Distinct products
  give no such assertion. The present bound uses no abc input.

## Computational evidence

For each table below, take every odd start from 1 through 2047
and every ordered choice of six entries with repetition. Compute
each next state by removing all factors of two from a x+b.
All tested numerators are positive. Keep only paths with seven
distinct states. Group the 28 products indexed by i≤j by value.
Count each start and choice word once if any group repeats, and
once in the square column if any repeated group includes a square.

| Allowed (a,b) | Kept | Collision | With square | Largest minimum among hits |
|---|---:|---:|---:|---:|
| (3,1) | 948 | 6 | 6 | 5 |
| (3,−1) | 912 | 0 | 0 | — |
| (3,5) | 892 | 3 | 2 | 707 |
| (3,1),(3,−1) | 59768 | 224 | 157 | 121 |
| (3,1),(9,−1) | 63813 | 64 | 26 | 145 |
| (3,1),(5,−1) | 62547 | 107 | 54 | 361 |
| (1,1),(5,−3) | 51262 | 660 | 296 | 147 |

For example the coprime-slope table gives the path
729,547,821,513,385,481,361 with 729·361=513². The ordinary row
also recovers the collision 245·5=35² from the source. These
are below the bound. The finite counts do not prove the theorem.

## Formal scope

[SignedGap.lean](SignedGap.lean) checks the integer residual
estimate. [SidonCollision.lean](SidonCollision.lean) checks the
balanced identity, its conditional bound and the mixed square
example. The leading comparison, word expansion and application
of the gap to a full orbit are paper deductions.
