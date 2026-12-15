> Original paper from [PR #171](https://github.com/AnarchoSystems/Collatz/pull/171). See the [edited research note](adaptive-digits.md) for the previously incorporated results. The additional paper arguments have not been independently certified.

# How much space does parity information need in actual numerals?

**Paper theorem with a Lean coding lemma.** Let T be shortcut Collatz,
halving even inputs and sending odd x to (3x+1)/2. Logs and entropies
are binary. Consider N successive distinct positive inputs, with N
tending to infinity. These may be least laps or prefixes of an escape.
Suppose their empirical forward parity processes converge on cylinders
to an ergodic law ν of entropy rate h. Fix D ≥ 1.

If a positive fraction along a subsequence are odd inputs at most N^D,
then h ≥ 1/D. For each fixed binary word w of length k and ε > 0,
all but o(N) of the odd inputs at most N^D contain at least

    (2^(−k)/h − ε) log N

overlapping occurrences of w in their **actual binary numerals**.
When h = 1/D these small odd inputs have normal fixed-word frequencies
up to o(1) in probability within any positive-density sample of them.
When h = 0 there cannot be such a sample.

In fact the limiting odd frequency p in the positive-fraction case
must equal α = log₃ 2. Hence h ≤ H₂(α) = 0.949955... and the
coefficient improves by at least a factor 1.0526 over counting
distinct inputs alone with measure rigidity. For instance the run
count is at least (1/(2h) − ε) log N outside o(N) exceptions, by
using 01 and 10.

The distinction from [PR #161](https://github.com/AnarchoSystems/Collatz/pull/161)
is that the digit heights grow with N before any stationary limit.
The extra factor over [PR #166](https://github.com/AnarchoSystems/Collatz/pull/166)
comes from coding **either** a numeral digit **or** a parity at each
position, depending on the past. This also yields the joint inequality
below without ergodicity.

## Coding two tracks at one bit per position

Put L = ceil(D log N)+1. Select any M ≥ δN of these small odd inputs
for fixed δ > 0. Sample uniformly from the selected rows. For its
integer x, pair the two length-L strings

    U_j = bit j of x,      V_j = parity of T^j(x),     0 ≤ j < L,

starting at the least significant bit. Pass to any subsequential
limit μ of the pair process seen at a uniform position in the row,
padding outside the row arbitrarily. This two-sided law is stationary
by telescoping. Write μ = ∫ μ_s dπ(s) for its ergodic decomposition.
Let h_U(s), h_V(s) be the marginal entropy rates in component s. Then

    1/D ≤ ∫ min(h_U(s), h_V(s)) dπ(s).                            (1)

For each j, either prefix through j−1 determines the other. Indeed,
adding 2^j preserves all earlier parities and flips parity j since
the j-step slope on the class has an odd numerator divided by
2^j (numerator 3 to the odd count). Thus, given the past, choosing
either current symbol conveys exactly the same information. The
[Lean lemma](../AdaptiveDigits.lean) proves that any such adaptive
choice, with arbitrary prefix-dependent integer weights summing to
B on the two outcomes, assigns total product weight B^L over all
L-bit inputs. For B positive this is exact probability normalization.

Here is the entropy argument. Given the full paired prefix, the two
conditional one-bit entropies agree pointwise. Let E_j be their common
value, a function of the sampled past. Then ∑ E E_j = log M by the
chain rule and distinctness. For j ≥ q discard all but the last q
pairs of conditioning. By concavity, even after mixing positions,
the conditional mean of E_j in each q-past class is at most the
smaller of the two one-bit entropies there. The first q positions
cost at most q. Taking the row limit gives

    1/D ≤ E_μ min{H(U_0 | past q pairs), H(V_0 | past q pairs)},

where the entropies inside the expectation depend on the realized
past. This finite-alphabet expression is continuous, including at
null classes after weighting. Martingale convergence gives the same
bound with the full joint past. The invariant component is measurable
from that past by backward word frequencies. Inside each component
the mean minimum is at most either marginal entropy rate, since the
joint past includes each individual past. This proves (1).

## Which components can pay?

In this array h_U(s) is either zero or one almost surely, and the
latter means fair independent digits. Here are details accounting
for the arbitrary selection of rows.

For the ambient sample of **all odd dates** in the N-step segment
use the same L, even on integers too large to fit. Form circle points

    w_d(x) = (x mod 2^d)/2^d,    1 ≤ d ≤ L.

Their uniform weak limits are invariant under doubling (move down
a row) and tripling. For consecutive odd inputs x,y with 2^v y=3x+1,
w_(d−v)(y) equals 3 w_d(x) + 2^(−d) modulo one for d>v. On Lipschitz
tests the summed error is O(1) per row plus O(v) for the discarded
ends. The sum of v is at most N between the first and last odd dates.
The two outer rows cost O(L). Divide by at least δNL.

By [Rudolph's rigidity theorem](https://doi.org/10.1017/S0143385700005629),
as applied in [paper 170, Theorem 2](https://rstation.ai/problems/collatz/papers/170),
the ambient limit is a mixture of Lebesgue and a doubling-invariant
zero-entropy law. The selected circle limit is doubling invariant
and dominated by 1/δ times the ambient limit. Thus its doubling
ergodic components also have entropy zero or are Lebesgue, by
uniqueness and affinity of ergodic decomposition (decompose the
ambient law into the selected fraction and the remainder).

In the paired process the circle point is read from the past as
0.U_(−1) U_(−2) ... modulo one. The error from finite row boundaries
vanishes by geometric summation. The backward shift becomes doubling.
The entropy of this factor equals the U entropy in each ergodic
component. In fact the first q past bits give the dyadic q-cell
except for an endpoint convention allowing at most two choices
in either direction. Hence the block entropies differ by at most
one bit. This proves the claimed dichotomy.

Consequently even **without ergodicity** of the original parity law,

    1/D ≤ ∫_{U fair} h_V(s) dπ(s).                               (2)

The parity marginal of μ is dominated by 1/δ times ν: at each fixed
offset j < L the selected dates shift injectively, and at most L
dates go beyond the segment. This bound passes to cylinders and
to the stationary extension. For ergodic ν the marginal is exactly
ν by extremality, and so is the parity marginal of almost every
component. Thus (2) forces fair mass at least 1/(Dh). Replacing h
by an average entropy in this last step for a mixture is unjustified.

## From arrays to individual numerals

A word w read high to low corresponds to its reversal on U. Fair
components give it frequency 2^(−k), so selected rows average at
least (2^(−k)/h − o(1)) log N occurrences. For the all-zero word,
padding could change the answer. Count only those reversed occurrences
with at least one 1 in the next r higher bits. These are inside the
true numeral and have fair probability 2^(−k)(1−2^(−r)). First take
the limit and then r arbitrarily large. For any other word at most
k occurrences per row straddle the padding boundary. Selecting the
violating rows if they had positive density proves the result.
At h = 1/D the lower bounds summed over all words exhaust the
available L positions and force actual length (D+o(1)) log N.

Finally, take the interval from the first to the last selected date.
Its length is at least δN−1, so its parity limit is again ν by
stationarity, domination and ergodicity. The endpoint log heights
differ by O(log N). In the logarithmic step formula the total error
from the +1 terms is O(log N) by distinctness and the harmonic sum.
Thus p log 3 − 1 = 0 as asserted.

## Scope

The same coding and limits apply to the mirror and +5 on positive
segments with adjusted bounded corrections. The Lean proof is for
the ordinary map. Neither the rigidity theorem nor the entropy limit
is formalized here. This does not force an ergodic limit or polynomial
heights on a counterexample. The remaining question is whether
the high-digit information can constrain the low-digit drift.
