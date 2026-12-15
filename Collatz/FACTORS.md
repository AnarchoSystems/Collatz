# How many different parity blocks must occur?

[Five aligned blocks](FiveBlocks.md) force a state repetition under a height bound when only two equal-weight words occur.
[Coded primitive substitutions](TileRank.md) gives a paper bound on parity matches at arbitrary shifts by cancelling affine corrections over several tiles.

See also [prime support before a high point](PeakSupport.md) for an unconditional tradeoff between repeated blocks and prime supply.

[Factors.lean](Factors.lean) counts different length-k parity blocks
starting anywhere along a single forward orbit. Write p(k) for the
count. The Lean proposition `Factors.Many n k m` means p(k)≥m.
This is a count of words, with no restriction on the number of turns.

[Two parity blocks](TwoTiles.md) proves on paper that two words can cover
only boundedly many initial aligned blocks on escape, when block length
is sufficiently large relative to the starting bit length.

Equal length-k parity blocks force their starts to agree modulo 2^k.
Thus all distinct states below 2^k give distinct words. This is also
the limit of the [rotation calculation](../obstructions/rotations/).
Instead of assuming that two words repeat, count **both sides** of
every low visit. Suppose x_T < 2^h and 3^a ≤ 2^(a+b). Then

* the next a steps stay below 2^(h+b), since x+1 grows by at most 3/2,
* the previous b steps stay below that same threshold by doubling.

For a finite bound on matching a shifted fixed word, see [binary uniform substitutions](BinarySubstitution.md).

## Escape

[Equal-weight blocks](EqualTiles.md) proves an existential collision
bound for any fixed number of aligned words of the same weight.
[Coded primitive uniform substitutions](DriftFreeTiles.md) give an effective logarithmic bound on parity matches on paper, even for unequal tile weights. The hypothesis concerns every factor of the target word.

An escaping orbit has no repetitions. Starting from n < 2^h, if T>a+b
and x_T < 2^h, the two windows [0,a] and [T−b,T+a] give

    p(h+b) ≥ 2a+b+2.

Take q=floor((T−1)/27), a=17q, b=10q, h=q. The elementary estimate
3^17 ≤ 2^27 suffices. So if p(k)<4k for all sufficiently large k,
then x_T ≥ 2^floor((T−1)/27) for every sufficiently late T.
This is `Factors.fast`. In particular an escape with arbitrarily
late subexponential returns needs p(k)≥4k at arbitrarily large scales.
This imposes no upper bound on p(k). A lower exponential envelope
still permits long individual contractions, so it does not imply
the [uniform expansion condition](CENTERED.md).

## Cycles

[Small combinations of block weights](WeightRelations.md) constrain the boundary period P/gcd(P,n) for a fixed number of words with nearby weights, in arbitrary order.

For a cycle of least period t starting below 2^h, the windows wrap
around and `Factors.cycle` yields p(h+b) ≥ min(t,a+b+1).
The next test is to control the minimum via the power gap 2^t−3^o.

The counting step works with either sign. The mirror cycles at 1, 5
and 17 have only 1, 3 and 11 phases respectively, and the minimum
with t is essential. For 3x+c with positive odd c replace x+1 by x+c
in the forward estimate. The factory can increase the initial height
and c without bound. No uniform height restriction follows from a
prescribed finite parity pattern.

## Conditional cycle bound

[FactorCycle.lean](FactorCycle.lean) checks `Factors.long_cycle`.
Assume [Diophantine.ABC 9 B](ABC.lean), the same explicit hypothesis
as in the [sparse argument](../obstructions/sparse/DIOPHANTINE.md).
For a positive cycle of least period t with

    t ≥ 270 (floor(log₂ B) + 30),    q = floor(t/270),

we have p(130q) ≥ 270q. Thus a family with p(k) ≤ 2k at every scale
has bounded period under that hypothesis. This includes the case of
many parity changes. There is no effective value of B supplied here.

Write a for the number of odd inputs and D=2^t−3^a. For any common
lower bound m on the cycle, `deficit` gives 3mD ≤ t·2^t using the
existing charge bound. Apply abc to 3^a+D=2^t and cancel powers of two
to get `min_power`

    m^10 ≤ B (6t)^10 2^t.

Taking m=2^(30q) violates this estimate at the stated threshold.
Rotate to a state below m. The 170q steps ahead and 100q steps behind
provide at least 270q phases with different length-130q words.

**Adversary check.** The gap estimate uses D positive for the ordinary
map. The mirror has the opposite sign, including its nontrivial cycles.
For positive odd translation c the charge bound allows an extra factor
c in the estimate for mD. The factory can exploit this. For instance,
the word of s ones followed by s zeros has a return for c=4^s−3^s
from x=3^s−2^s. Indeed x+c=2^s(2^s−1),
so the first s odd steps give 3^s(2^s−1)−c = 2^s x, followed
by s halvings. The word has least period 2s and p(k)≤2k for k≥1.
For k≤s there are two constant words and at most 2(k−1) words with
a change. For k>s simply count phases. Common factors of c and x
may be divided out without changing parity. This example is a direct
calculation on paper. The signed charge and the height cost, rather
than the word count alone, are essential.

The theorem leaves high-complexity cycles open. Even for a fixed B
it gives no exclusion when all 270q phases required by the theorem
are present. A highly irregular cyclic word may easily pass that test.

## One repeated word forces a strongly contracting segment

[FactorCycle.lean](FactorCycle.lean) also checks an estimate at arbitrary
scales. Let a be the odd count in one lap of length t and D=2^t−3^a.
For integers h,d≥0 use either of the following inputs.

* The numerical inequality t·2^t < 3·2^h D suffices by `short_of_gap`.
  This condition needs no external hypothesis.
* Given `ABC q B`, use B(6t)^(q+1) 2^t < 2^(h(q+1)) instead.
  This version is `short_of_abc`.

In either case, two different phases of a least-period cycle sharing
the next h+d parity bits force at least one of the phases to start
a segment of length s<t with odd count u satisfying

    3^u · 2^d < 2^s.

This is a statement about the nominal multiplier. The additive
correction can reduce the actual size of the drop. The reason is
that one of the two states must be at least 2^(h+d). Without the
displayed inequality its entire future would stay at or above 2^h,
contradicting the charge bound. `collision` and `all_phases` package
the abc version. With no such segment every phase has a different word.

**Asymptotic consequence on paper.** Assume the abc hypotheses for
all fixed q with constants allowed to depend on q. Consider a family
of cycles of increasing least periods with p(k)≤Ck for all k and a
fixed C≥1. For any 0<δ<1/C, choose k=floor((t−1)/C) and d=ceil(δt).
Take q with 1/(q+1)<1/C−δ. Then h=k−d eventually meets the second
input and p(k)<t forces a repetition. Thus some segment in each
sufficiently large cycle has s−u log₂ 3 > δt. A family whose largest
such deficit is o(t) must therefore have unbounded complexity ratios.
This is compatible with words of high complexity. The two-run factory
example has a segment of s halvings in period 2s, so a linear deficit
is entirely possible. No bound on deficits of ordinary cycles is known
from these arguments.
