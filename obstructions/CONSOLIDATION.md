# Which finite witnesses survive at all depths?

Two arguments can fail for the same logical reason even when their
arithmetic is different. In steering we can change the ancestor. In
sampling we can change the first sampled integer. In both cases the
price of doing so can be measured. In the small-support cycle argument
the decisive fact is instead that two observations concern **the same
phase of a closed lap**.

## Keep the witness in the statement

Use the shortcut map T for times, and count odd-to-odd jumps for sample
gaps. Here n ≥ 1. Each row fixes the rule before varying n.

| Question | Quantifiers and retained data | Status and limit |
| --- | --- | --- |
| [Progressions](HORIZON.md#every-progression) | For every x,m > 0 with 3 ∤ m and every n there exist j,t ≥ 0 with T^t(x + 2^n j) = m. | [Optional Mathlib, uniform_time_all](../optional/sieve/Sieve/Uniform.lean) even bounds t for arbitrary modulus. The ancestor can change with n. Neither cycles nor escape are excluded. |
| [Translated visits](../Collatz/polymaps/TRANSLATED_VISITS.md) | For every fixed finite rule table, gap cap H, finite rational tag set and finite-rank group, there is C such that every run of n distinct samples starting at y has n ≤ log₂ y + C. | Paper argument using the unit-equation theorem. No bounded-gap tail on escape. Infinite sampling on a cycle may repeat small states. The constant is ineffective here. |
| [Two odd primes](../Collatz/EXTREMAL_PRIMES.md) | For every putative nontrivial ordinary lap with full support {2,p,q}, some odd phase equals 5. | [Checked local identities](../Collatz/PRIME_REUSE.md) and [checked arithmetic core](../optional/sieve/Sieve/ExtremalPrimes.lean), paper reduction from a lap. Closure is essential. No escape conclusion. |

All comparisons and the final test below are paper deductions. They use
no pending results or conjectural Diophantine estimates.

## A common obstruction with a size parameter

Let W₁ ⊇ W₂ ⊇ … be sets of positive integer starts and let h(n) be
their minima, with min ∅ = ∞. Then

    (∃ y, ∀ n, y ∈ Wₙ)  iff  (∃ M, ∀ n, ∃ y ≤ M, y ∈ Wₙ).

Indeed, bounded minima eventually stabilize, and nesting takes care of
earlier levels. This only fixes y. Any further choices hidden inside
membership still need a separate argument.

**Steering.** Take Wₙ to be the ancestors of m in x + 2^n ℕ, without
a time cutoff. All are nonempty. Either x reaches m and h(n) = x
throughout, or h(n) ≥ x + 2^n throughout. Their intersection can
contain only x. Even perfect compatibility of the observed residues
(they are all reductions of x) says nothing about membership of x in
the basin. For m = 1, boundedness for every x is exactly Collatz.
Even h(n) = o(2^n) for each x would merely rephrase it.

**Sampling.** Take Wₙ to be the possible first sampled states for n
pairwise distinct samples. Truncation gives nesting. The bound gives
h(n) ≥ 2^(n−C). This is sharp up to a constant factor for one fixed
choice of data. For the ordinary rule, H = 1, tag −1 and group ⟨2,3⟩,
[the explicit run](../Collatz/polymaps/TRANSLATED_VISITS.md#sharpness-and-scope)

    yᵢ = 3^i 2^(n−i) − 1,    0 ≤ i < n,

gives h(n) ≤ 2^n − 1. Only the start needs to vary. Above the small
landing threshold, exact links consume the binary valuation of the
denominator-cleared payload even when the real state grows. Distinctness
limits resets at small landings. For a fixed deterministic map, arbitrarily
long runs from the same y would also give an infinite sampling schedule
by finite branching (at most H next gaps). The height estimate already
rules out that premise. It says nothing about unbounded gaps.

The distinction is the direction of the estimate. Sampling **proves**
the exponential cost. Steering gives that cost **if** x misses m.
The lower bound alone is compatible with every level being inhabited.
For example x = 1, m = 5 realizes the second steering case inside the
ordinary map since 1 cycles with 2. In [Family.periodic](../Collatz/Family.lean)
even the translation may change with the requested word. To apply the
same argument there one must fix b or bound the pair (b,y), and keep
the prefix requests nested.

## Where the analogy stops

In the [extremal lap](../Collatz/EXTREMAL_PRIMES.md), coprimality
forces alternating prime powers. Multiplying around m odd phases
cancels the endpoints and gives 2^E ≤ (16/5)^m < 4^m, where E is
the sum of division exponents. Thus some exponent a equals 1.
The prime at its source recurs two jumps later and divides 2^a + 3 = 5.
If every 5-phase were divisible by 25, the same two-jump identity
would force 25 | 2^a + 3 at each such source, hence a ≥ 3 on half
the lap. This contradicts E < 2m. More directly, at the unit step
itself the two flanking 5-powers cannot both be multiples of 25.

This pins down an integer on the given lap. There is no exchange of
depth and start. The mirror also has E < 2m (its product factors
are smaller), and its odd lap 5 → 7 → 5 survives the entire pinning
argument. The first separating step is evaluation at 5. The ordinary
odd successor is 1, the mirror successor 7. For +5 even consecutive
coprimality fails at 5 → 5. On an open segment the endpoint ratio
remains in the product and there is no cyclic alternation premise.

## A test beyond bounded height

Does the forced prefix growth account for the entire time cost of
steering, up to a constant? Use x = 1 and target 5 so that failure
of the limiting start is known independently. Let τ(k) be the least
shortcut time to 5 from **any** 1 + 4^k j, j ≥ 0. Steering gives
finiteness. Put B(k) = 2k + k log₂ 3 − log₂ 5.

**Paper claim.** τ(k) − B(k) tends to +∞. The lower bound from
the forced prefix alone misses an unbounded cost even when we optimize
over all ancestors. This uses the same external finiteness theorem as
the sampling argument.

For k ≥ 3 we need j ≥ 1. By [affine](../Collatz/Core.lean), at time
i ≤ 2k the difference from the orbit of 1 is
2^(2k−i) 3^⌈i/2⌉ j ≥ 4^k (√3/2)^i ≥ 3^k. Hence no early hit.
At time 2k the state is 1 + 3^k j. Suppose the remaining r steps have
a odd inputs at zero-based positions i₁ < … < iₐ. Composing the steps
gives

    5 · 2^r = 3^(a+k) j + 3^a + Σ_{h=1}^a 3^(a−h) 2^(i_h).

Each odd correction contributes its prefix denominator and all later
odd multipliers. In particular 5 · 2^r > 3^k, giving the baseline
and forcing r to grow. If 2k + r ≤ B(k) + C for fixed C ≥ 0, then

    3^a j < 2^C.

There are only finitely many pairs (a,j). Fix one and divide the
displayed identity by 5 · 2^r. The a+2 positive summands add to one.
They lie in the multiplicative group generated by 2, 3, 5 and j.
Its (a+2)-fold direct product has finite rank, and positivity rules
out every vanishing subsum. By [Evertse, Schlickewei and Schmidt,
Theorem 1.1](https://arxiv.org/abs/math/0409604) there are only
finitely many such ordered tuples, including for a = 0. The coordinate
3^a / (5 · 2^r) determines r. Thus r is bounded for this pair, so
k is bounded too. Taking the finite union proves the claim.

The extra information is the **uncancelled constant** from the base
orbit returning to 1. The translated-register proof has to allow
exact cancellation. Here the positive sign prevents it. In the mirror
the shortcut orbit of 1 is fixed, the prefix multiplier changes and
suffix corrections are negative, so this positivity argument does not
transfer. For +5, scaling both start and target by 5 reproduces the
ordinary calculation on multiples of 5 (with the same scaled family
of starts). Thus this cost does not single out translation 1.

The test is independent of any unknown orbit behavior. It gives no
basin merger, no effective depth threshold here and no rate of
divergence. A quantitative next test is to bound the number of depths
with slack at most C using the explicit solution count in Theorem 1.1.
A count alone would still not locate the last exceptional depth.
