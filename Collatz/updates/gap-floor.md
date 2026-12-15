# How strong may a power-gap hypothesis ever be?

15 December 2026. `Range.LogBound` is the external estimate behind `M > 3.005m`,
the lap fraction results and `Frequency.tall_min`:

    ∀ t a d, 1856 < t → 0 < d → 3^a + d = 2^t → 2^t ≤ t^15 · d.

Quoting a better linear-form estimate would lower the exponent 15 and sharpen
everything downstream, so it is worth knowing where the attempt must stop.
This entry fixes the floor: the exponent can never be brought to 1.06 or below,
because the convergents of `log 3 / log 2` produce pairs whose gap is smaller
than that. Any proposed strengthening has to survive the pairs listed here, and
the pairs are explicit, so the check is mechanical.

[GapFloor.lean](../GapFloor.lean) uses Std and `Collatz.Core` only. Every
inequality below is checked by the kernel with `decide +kernel`.

## Checked pairs

`GapBound p q T` is the hypothesis `(2^t)^q ≤ t^p · d^q` for all `t > T` with
`3^a + d = 2^t` and `d > 0`; the exponent of `t` is `p/q`, and `LogBound` is
`GapBound 15 1 1856`.

| a | t | `t·d < 2^t` | least exponent `c` with `2^t ≤ t^c·d` |
| --- | --- | --- | --- |
| 5 | 8 | yes | 1.433 |
| 41 | 65 | yes | 1.072 |
| 306 | 485 | yes | 1.114 |
| 15601 | 24727 | yes | 1.079 |
| 79335 | 125743 | yes | 1.066 |
| 190537 | 301994 | yes | 1.312 |

The exponents in the last column are computed in floating point and are not
part of the Lean statements; the Lean statements are the inequalities
`t·(2^t − 3^a) < 2^t` (`gap_65` … `gap_301994`) and the two refutations

* `not_gapBound_one`: `¬ GapBound 1 1 1856`, from the pair `(15601, 24727)`;
* `not_gapBound_106`: `¬ GapBound 53 50 1856`, from `(79335, 125743)`, where
  the kernel checks `¬ ((2^t)^50 ≤ t^53 · d^50)` directly.

The pairs are the convergents `t/a` of `log 3 / log 2` with `2^t > 3^a`. The
denominators 306, 485 and 301994 are the same numbers that appear as
approximation records in [observations](../../obstructions/observations/OBSERVATIONS.md)
and in Eliahou's period formula ([FACTS.md](../../FACTS.md)); they are one
phenomenon, not three.

## Why the floor is permanent

Write `θ = log 3 / log 2`. For a convergent `t/a` the classical estimate
`|θ − t/a| < 1/(a·a')`, with `a'` the next denominator, gives
`|t − a·θ| < 1/a'  ≤ 1/a`, hence

    d/2^t = 1 − 2^(a·θ − t) ≤ (log 2)·(t − a·θ) < 0.7/a ≈ 1.1/t.

Convergents alternate around `θ`, so infinitely many of them have `t > a·θ`,
that is `2^t > 3^a`, and for each of those `t·d < 2·2^t`. Any hypothesis of the
form `2^t ≤ t^c·d` with `c ≤ 1` is therefore false for infinitely many pairs,
not merely unproved. This is a paper proof using standard continued-fraction
facts; only the five instances above are checked in Lean.

The same bound holds on the other side. `mirror_gap_19`, `mirror_gap_1054` and
`mirror_gap_176251` record `t·(3^a − 2^t) < 3^a` at the convergents where `3^a`
exceeds `2^t`. Arguments that need the gap in that direction — the mirror side,
and any escape estimate that compares `3^a` above `2^t` — face the identical
floor.

## The admissible window

Putting the two ends together, a hypothesis of this shape can only live in

    exponent ∈ (1.066, 15],

the upper end being what the tree currently quotes and the lower end being what
the convergents forbid. Three consequences for screening:

* An argument that needs the gap to be at least `2^t/t` (or `2^t/t^(1+ε)` with
  `ε` below `0.066`) is refuted, not open. Before investing in such an
  estimate, evaluate it at `t = 125743`.
* Conversely, nothing here suggests the exponent cannot be reduced towards
  about 1.07. Each unit of reduction feeds directly into `Frequency.tall_min`
  (`m ≤ t^16`), so an estimate with a smaller exponent would tighten the
  minimum cap and all the window caps that depend on it.
* The floor is sign blind: it constrains `2^t − 3^a` and `3^a − 2^t` equally,
  so it cannot distinguish the ordinary map from the mirror, and no proof can
  be built on the gap alone. What the ordinary map adds is the *direction*:
  `cycle_ratio` forces `3^a < 2^t` on a lap, which is the step the mirror fails.

The finite-range estimates in [ScaledGap](../ScaledGap.md) and
[PowerSpacing](../PowerSpacing.md) are unaffected: they allow factors as large
as `2^(65(q−1))` and are proved rather than assumed, so they sit far above the
floor.

## Question

What is the least exponent that an explicit two-logarithm estimate currently
yields for this specific form, as opposed to the value 15 the tree quotes?
Rhin's arithmetical method is the source cited in
[LITERATURE.md](../../obstructions/LITERATURE.md) for the linear independence
measure of `1, log 2, log 3`, and the literature on the irrationality measure of
`log 2` and `log 3` has moved since; a current figure, with the threshold on `t`
made explicit, would be the single cheapest improvement available to the cycle
estimates in this tree.
