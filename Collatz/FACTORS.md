# How many different parity blocks must occur?

[Factors.lean](Factors.lean) counts different length-k parity blocks
starting anywhere along a single forward orbit. Write p(k) for the
count. The Lean proposition `Factors.Many n k m` means p(k)≥m.
This is a count of words, with no restriction on the number of turns.

Equal length-k parity blocks force their starts to agree modulo 2^k.
Thus all distinct states below 2^k give distinct words. This is also
the limit of the [rotation calculation](../obstructions/rotations/).
Instead of assuming that two words repeat, count **both sides** of
every low visit. Suppose x_T < 2^h and 3^a ≤ 2^(a+b). Then

* the next a steps stay below 2^(h+b), since x+1 grows by at most 3/2,
* the previous b steps stay below that same threshold by doubling.

## Escape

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

For a cycle of least period t starting below 2^h, the windows wrap
around and `Factors.cycle` yields p(h+b) ≥ min(t,a+b+1).
The next test is to control the minimum via the power gap 2^t−3^o.

The counting step works with either sign. The mirror cycles at 1, 5
and 17 have only 1, 3 and 11 phases respectively, and the minimum
with t is essential. For 3x+c with positive odd c replace x+1 by x+c
in the forward estimate. The factory can increase the initial height
and c without bound. No uniform height restriction follows from a
prescribed finite parity pattern.
