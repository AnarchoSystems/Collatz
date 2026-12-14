# Comparing odd counts inside two regions

[LocalEnvelope.lean](../optional/sieve/Sieve/LocalEnvelope.lean) proves
the local comparison needed in [issue 37](https://github.com/AnarchoSystems/Collatz/issues/37).
The map is the shortcut map. Write x_i and z_j for trajectories starting
at x and z. They can be two regions of the same orbit.

## Checked results

Suppose d,e > 0 and z > 0. For every i,j,h with h ≥ 2, i+h ≤ d and
j+h ≤ e, assume

    x_(i+h) z_j ≤ 9 z_(j+h) x_i,
    x_(i+h) ≤ 3 z_(j+h).

If P and Q count odd inputs in the d and e steps respectively, then
`LocalEnvelope.ordered` gives

    P e < (Q+1) d + e.

In particular, P ≥ p+1 and Q+1 ≤ q force p e < q d. The strict sign
will matter even when the two nominal slopes agree.

1. **Equal lengths.** For any two equal-length Boolean words with an
   excess of at least two true bits in the first, `extract` finds factors
   1w1 and 0w0 starting at a common offset. It scans from the right.
   When there is only one excess bit, the scan either already found
   such factors or the first mismatch after a common prefix is 1 against
   0. Prepending another 1 against 0 then completes the pair.
2. **Endpoint comparison.** Let X → H and Z → L follow those two
   factors for 3x+b with positive odd b. Write A = 3^(count w), where
   count measures true bits, and B = b times the affine correction of w.
   With D = 2^(length w + 2), `traced` uses

       D H = 9 A X + 6 B + C,      D L = A Z + 2 B,
       C = 3 A b + 2^(length w + 1) b > 0.

   If H Z ≤ 9 L X and Z > 0, cancellation gives
   (6B+C) Z ≤ 18 B X. Thus Z < 3X, even allowing B = 0 in the
   proof. Substitution gives H > 3L. This is `endpoints`.
   The two displayed hypotheses on all subsegments therefore preclude
   a gap of two on any equal-length pair. The bridge to actual shortcut
   iterates is `aligned`.
3. **Unequal lengths.** The resulting bound of one on excess counts
   implies the strict inequality by `density_gap`. If d > e, remove
   the first e bits from the first word. They have at most Q+1 true
   bits. Apply induction to the remainder against the second word.
   For e > d remove the first d bits of the second word, which have
   at least P−1 true bits. Equal lengths give the strict bound directly.

## Intended use on a finite window, on paper

The target is to rule out c R^t ≤ y_t ≤ 3 c R^t for every t through
2048k on a sufficiently large, nonrepeating k-bit orbit segment.
Here c,R > 0 can change between windows. The first test above follows
by cancellation. When R ≥ 1 the second test holds for two disjoint
regions in temporal order. When R ≤ 1 put the later region first.

The proposed assembly uses the imbalance in [PR 36](https://github.com/AnarchoSystems/Collatz/pull/36)
in each region. In the first region take two equal-length segments of
length d with counts at least p+1 and at most p−1. Use e,q in the
second region. Applying `ordered` to the first high and second low
gives p e < q d. Comparing the second high to the first low with
the unequal-length cross test would give 3^(qd) ≤ 2 · 3^(pe) if
the first low correction raised to e is at most two. This would
contradict the strict inequality. The required correction estimate,
bounded samples and full window conclusion remain separate work.
For row size, `Factors.ahead` with horizon 12k and allowance 9k
uses 3^12 ≤ 2^21 to keep the first sample starts below 2^(10k).
The same reasoning applies with 24k in place of k for the second
region beginning at 23k.

## Controls and limits

`controls` checks the ordinary example 7 → 26 against 2 → 1 in three
steps. For b = 5, 3 → 22 against 2 → 2 also passes the product test
and has H > 3L. Both examples follow 111 against 010.

For the mirror the corrections enter with negative signs. Even with
words 11 against 00, X = 1 and Z = 4 both finish at 1. The product
test passes while both strict conclusions fail. Reversing the product
test would lose the implication from a factor-three fit. The same
argument therefore gives no mirror analogue.

These comparisons neither rule out escape nor settle cycles. The
intended application would limit how closely an escaping trajectory
can follow a geometric progression over short intervals. The
nonrepetition requirement in that application excludes short cycles
and makes checks on quickly converging examples uninformative.
