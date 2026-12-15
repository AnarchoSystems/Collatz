# What do both ends of a Collatz history force in the integer between them?

**Paper theorems.** Take N consecutive distinct positive inputs of shortcut
Collatz, with N tending to infinity. These can be initial segments of
an escape, or least laps. Logs are binary. Put

    λ = log 3,  α = 1/λ,  H = H₂(α) = 0.9499555...

Here H₂ is binary entropy. Fix any base B = 2^a 3^b > 1 with nonnegative
integer exponents. The following statements concern actual numerals,
with no leading zeros. Word counts allow overlaps.

* **At the critical size.** For X = N^(1/H + o(1)), all but o(N) inputs
  x ≤ X have (1/H + o(1)) log N bits and each fixed k-digit word has
  frequency B^(−k) + o(1) in base B. No ergodic hypothesis is needed.
  The exception convention throughout is for each fixed positive tolerance.
  Below this exponent, x ≤ N^(1/H − ε) already selects o(N) dates.
* **At other polynomial sizes.** Suppose the empirical shortcut parity
  processes converge on cylinders to an ergodic law ν of entropy rate h.
  If a positive fraction along a subsequence have x ≤ N^D (fixed D),
  then ν has odd probability α and 1/D ≤ h ≤ H. Outside o(N) exceptions
  among all dates, every such x contains at least

      (B^(−k)/(h log B) − ε) log N

  copies of each fixed word, for any ε > 0. In particular at D=1/h
  the actual numerals have uniform fixed-word frequencies.
* **Balanced ternary.** In the second case the number of nonzero
  balanced ternary digits is at least (2/(3λh) − ε) log N, in particular
  more than 0.4427 log N for almost all such dates in the same sense.
  In the first case this weight divided by log N tends to 2/(3λH).

These statements have content when polynomially small values occupy a
positive fraction. They do not force that hypothesis. For instance,
approaching the critical counting exponent with a vanishing fraction
of a much longer trajectory is outside the first assertion.

The binary starting point is [PR 171](https://github.com/AnarchoSystems/Collatz/pull/171).
For a mixed base, the forward parity determines only part of each digit.
The rest comes from the incoming history, which may have collisions.
The proof prices these collisions locally using the calculation in
[ternary entropy](ternary-entropy.md). The signed weight question is
related to [paper 272](https://rstation.ai/problems/collatz/papers/272),
which also treats heights far beyond the polynomial regime. No claim
of a better general escape estimate is intended.

## 1. Which local distributions may be used?

Select any M ≥ δN of the indicated small dates along a subsequence,
δ > 0 fixed. Write n = log N. The following property will suffice.

For a fixed finite parity cylinder test E, the fraction (relative to N)
of selected dates sent into E by **any injective assignment** of dates
within distance Cn is at most

    η + K(C,η) ν(E) + o(1),                                  (1)

for every fixed C,η > 0. Here ν in the first case is Bernoulli(α).
Tests can look in both directions. Discard O(n) boundary dates.

In the ergodic case (1) follows immediately by counting all dates.
Between the first and last selected dates the empirical parity law
is again ν by stationarity of every limit, domination and extremality.
The endpoint logs differ by O(n), and the cumulative log corrections
are O(n) by distinctness and the harmonic sum. Hence the odd probability
is α, and h ≤ H.

Here is a separate argument in the critical case. For any dyadic
cutoff 2^l let C_l count segment inputs below it. The length-l clock
loses at most l final dates. Endpoints below 2^(l−1) cost at most
C_(l−1) by injectivity. Otherwise the source x and its negative mate
x−2^l follow the same word and the latter stays negative. Their
endpoints differ by 3^q, q the odd count, so 3^q > 2^(l−1).
There is at most one source per word. Thus

    C_l ≤ C_(l−1) + l + Σ_{q>α(l−1)} binom(l,q)
        ≤ 2^(Hl + O(log(l+2)))

by summation. This uses the shell trick of
[paper 186, Lemma 8](https://rstation.ai/problems/collatz/papers/186)
without a forbidden word. In particular the selected lengths are
n/H + o(n) outside o(N) exceptions.

For any collection of distinct dates of heights (log values)
n/H + o(n), follow l = ceil(n/H + o(n)) steps, taking the upper
envelope for l so each starting integer fits. For any fixed γ > 0,
all but o(N) endpoints have heights at least n/H − γn by the same
count. Thus q ≥ αl − o(n) in probability relative to N, using
the log equation. Indeed the correction along l distinct inputs
is O(log(l+1)). The word at such a date has Bernoulli(α) frequencies
for each fixed pattern outside o(N) exceptions. To see this, words
with q ≥ αl − τl each have Bernoulli probability at least
2^(−Hl−O(τl)). Bad frequencies have exponentially small total
probability by splitting occurrences into disjoint residue classes
modulo the pattern length and applying the independent bounded-sum
inequality. Choose τ sufficiently small and use word injectivity.
In particular q = αl + o(n), so endpoint heights are again n/H + o(n).
All these o(n) envelopes can be chosen by diagonalization.

Iteration a fixed number of times proves the same frequency conclusion
on forward intervals of any fixed multiple of l (whole blocks suffice).
For (1), partition time into bins of length floor(Ln) with L large.
Ignore the first ceil((C+2)n) selected dates in each bin, costing
at most ηN for L sufficiently large. At least n earlier
selected windows now cover the image when the windows have length
a fixed multiple of l larger than (L+C+2)n. Summing E counts in all
these windows and dividing by n gives (1), since assigned images are
distinct. Window ends cost O(1) per window for a fixed test.

## 2. A circle measure for mixed bases

Use all N dates, and depths d=1,...,m with m of order n.
Form the empirical probability P of x/B^d modulo one, and its
submeasure O from odd dates, with the same denominator Nm. Use
the same letters for weak limits. Let A,C denote pushforwards by
doubling and tripling. Both measures are invariant under A^a C^b
by telescoping depths. The step equation gives

    (A−I)P = (C−I)O,

by shifting time, since the additive errors on Lipschitz tests
average O(1/m). For a,b positive put

    Q = Σ_{j<a} A^j O + A^a Σ_{j<b} C^j P,                    (2)

with sums starting at zero. Then (C−I)Q = 0 by telescoping, so
A^a Q = Q as well. Also Q = CQ dominates A^a C^b P = P.
Summing A^j Q for 0 ≤ j < a gives a jointly invariant majorant.
For a=0, C^b fixes P and O, and Σ_{j<b} C^j P works by the step
equation. For b=0, (2) still gives a jointly invariant majorant
after summing over the a powers, for O.
In this last case restrict selection to a fixed distance r ≥ 1
from the strictly previous odd date. The selected measure after A^r
is dominated up to a constant by CO since 2^r x = 3y+1 there.
Applying an additional power of A to complete a multiple of a
gives domination for the selected measure itself.

Such a restriction to one r is always possible after taking a
subsequence and retaining positive density. By (1), dates preceded
by R even inputs have arbitrarily small relative count for large R.
The ergodic law with positive odd probability has no infinite even tail.

By [Rudolph's theorem](https://doi.org/10.1017/S0143385700005629)
as in [paper 170](https://rstation.ai/problems/collatz/papers/170),
the jointly invariant majorant decomposes after normalization into
Lebesgue and a part with zero doubling and tripling entropies.
The latter has zero B entropy too: a B-adic partition to depth j
is refined up to bounded multiplicity by a binary partition to
depth ceil(j log B). By domination and invariance under ×B, the
selected limit has the same dichotomy by ergodic decomposition.

Equivalently, take the base-B digits low to high at a uniform
position, passing to a stationary two-sided limit, with arbitrary
padding beyond the ends. The digit law is a mixture of a fair iid
part of mass f and a zero-entropy part. Indeed the past digits read
backward give the circle factor for the inverse shift, with only
the two endpoint conventions at B-adic rationals. A length-j word
and the corresponding j-cell each allow at most two choices of the
other, so entropy rates agree. Lebesgue lifts to fair digits.

## 3. Paying for the digits in blocks

Take m = ceil(log_B X)+1 (X=N^D in the second case). We prove

    log M ≤ m (f h log B + o(1)),                              (3)

along a convergent subsequence, with h=H in the critical case.
Here M denotes the retained sample with fixed r. The proof uses
a second, fixed block length d, sent to infinity after N.

At depth j the auxiliary data are the first aj future parities
and the first bj backward gaps. Starting at the current integer
y_0=x, a backward gap goes to the strictly previous odd input:
3 y_(i+1) = 2^g_i y_i − 1. Thus the first gap is r even when
x is even. These data determine x modulo B^j by the Chinese
remainder theorem. Future parities determine the binary residue by
the odd numerator of the slope. The inverse equation determines
the ternary residue by iteration. Drop the first bm+1 odd dates
and their selected successors at distance r, at cost O(m), to
ensure sufficient past. Future data can be extended past the end
or the last am dates discarded.

For each next block of d digits we describe the **increment of the
auxiliary data**, keeping the earlier data available to the decoder.
Two bounds are needed.

1. Outside a fraction tending to zero of row-block pairs, the
   increment has a description in (h log B + o(1))d bits.
   The ad forward bits use a typical set for ν. For u=bd incoming
   gaps let S_i be the sum of the first i gaps in this block.
   Typically max_{i≤u}|S_i−λi| ≤ τd for arbitrarily small fixed τ.
   The gaps are read off the preceding ceil(λu+τd) parity bits,
   whose typical set costs at most (h+τ)ceil(λu+τd) bits.
   These claims follow from the ergodic theorem (also for reversed
   time) and Shannon–McMillan–Breiman, then τ tending to zero.
   For a zero exponent omit that side entirely.

   More explicitly, failures are fixed finite cylinder tests for
   fixed d, of ν-probability tending to zero. At each block offset
   the forward starting dates are a common translate. The incoming
   starting dates are also distinct since r is fixed and then the
   odd list shifts by a common number of ranks. Their distance has
   mean O(m) over selected rows: each inter-odd gap is used at most
   bm times and all gaps sum to at most N. Truncate at Cn by Markov,
   then apply (1) uniformly in offset. First let N, then d grow
   for fixed C,η, then take C large and η small. For exceptional
   blocks the ad bits can be sent raw, the u gaps in self-delimiting
   integer codes. Mean sum of these gaps per block is O(d) by the
   same multiplicity argument with u in place of bm. By concavity,
   a fraction p of exceptions thus costs O(d p log(2+1/p)) bits
   on average per block, negligible as p tends to zero.

2. On typical blocks, given the next d actual digits as well,
   the increment costs only O(τd + log(d+2)) bits. The forward
   extension is determined. For the other side the new residue
   modulo 3^(b(j+d)) and the old gaps give the current backward
   ancestor z=y_(bj) modulo 3^u, by cancelling 3^(bj). Put

       c_0=0,  c_(i+1)=2^g_i c_i + 3^i

   with local gap indexing. Then c_u ≡ 2^S_u z mod 3^u and
   c_u ≤ u 3^u 2^(2τd) by expanding the sum and using the prefix
   bounds on S. At fixed S_u the integer c_u recovers the gaps:
   subtract 3^(u−1) and take the 2-adic valuation for the last
   gap since c_(u−1) is odd when u>1. Iterate, recovering the
   first gap from the total. Thus encoding S_u and a list index
   within that residue class suffices. This step prevents charging
   an ambiguous past as though all its gaps were free.

Use a uniformly random initial offset from 0 to d−1, known to both
sides, so the complete blocks sample the stationary digit limit.
Encode initial and final fragments by raw auxiliary data at mean
cost O(d). In the zero-entropy digit part a list of ≤ 2^(τd)
words covers probability tending to one by the entropy bound and
Markov's inequality for information. Use method 2 with a list
index for typical blocks on this list, method 1 for the remaining
typical blocks, and raw coding for exceptions. A fixed two-bit
flag per block suffices. For fixed d the empirical list probability
converges after offset averaging, so method 1 is needed on at most
f+o(1) of all blocks in the iterated limit. Lengths for fixed lists
can be rounded up and the gap codes are prefix-free. The decoded
data determine x modulo B^m, hence x and the row by distinctness.
Uniform rows require at least log M bits in mean for every offset.
This proves (3) after τ tends to zero.

## 4. Reading the consequences

The fair component supplies at least f B^(−k) of the positions for
each word. Padding with zeros causes no problem: require at least
one nonzero digit in the next R higher places, then let R grow.
This loses at most a factor B^(−R) of the fair contribution.
Since the selection could start with any positive fraction of
violators, (3) proves the stated bounds. At the critical size or
D=1/h the fair mass is one, with true lengths asymptotic to m.

For balanced ternary convert ordinary ternary digits from low to
high, carrying 1 when the digit plus carry is at least 2. An input
0 or 2 resets the outgoing carry independently of the incoming one.
In the fair part the prior R digits fail to fix the carry only with
probability 3^(−R), and given the fixed carry the next output is
nonzero with probability 2/3. Use the same padding test and let R
grow. At fair mass one this gives the matching upper bound too,
as only one extra leading position is possible.

**Controls and gap.** The proof survives for positive segments of
the mirror and +5: replace the inverse correction by its fixed
multiple (a unit modulo 3), and in the critical shell count for
+5 use x−4·2^l instead. Its first l inputs are at most
−3·2^(l−i) at step i by induction, since each step at z ≤ −3
is at most z/2. This changes the odd threshold by only a constant. For the mirror
negative inputs stay negative. No map has been separated. The open
question is whether the high-digit constraints can be combined with
the low-digit parity drift to rule out the critical population,
or escape at much greater heights.
