# How much of a lap can a height-threshold hypothesis ever see?

15 December 2026. Several active results are conditional on the orbit being
high where they are applied: `dyadic_minimum` wants `4^N ≤ m`,
`minimum_count` wants `2^N 3^(N²) < m`, [PeakRadical](../PeakRadical.md)
wants `M ≥ 9^N` and `M ≥ (36B·2^N)²` at the window maximum, and
[R19](../MOVING.md#whole-run-support) wants `x+1 ≥ 36B·2^(12n)` at the entry
of an odd run. The [cycle-scope review](../ASSESSMENT.md#cycle-scope-of-the-window-prime-counts)
already caps the windows whose threshold sits **at the minimum**, using
`Frequency.tall_min` (`m ≤ t^16` under `Range.LogBound`). This entry supplies
the missing half: a cap that applies wherever in the lap the threshold sits,
and that needs no bound for linear forms in logarithms.

[HeightCap.lean](../HeightCap.lean) uses Std and `Collatz.Core` only.

## The envelope

`HeightCap.envelope` proves, for every `n` and `t`,

    2^(odds n t) · (run n t + 3) ≤ 3^(odds n t) · (n + 3).

The shifted state `x+3` is multiplied by exactly `3/2` at an odd step
(`(3x+1)/2 + 3 = (3/2)(x+3) − 1`) and does not increase at an even step, so
odd steps are the only currency for height. There is no positivity, growth,
freshness or cycle hypothesis. `reach_cap` and `threshold_cap` are the
contrapositive form: a window of `N` odd steps whose far end must satisfy
`height ≥ C^N` forces

    (2C/3)^N ≤ entry height + 3,
    i.e.  N ≤ log(entry + 3) / log(2C/3).

**This is sign blind.** With the shift `x+b` the odd step is exactly
`(3x+b)/2 + b = (3/2)(x+b)`, so the same inequality holds for the `3x−1`
mirror and for `3x+5`; the mirror lap 5 → 7 → 10 satisfies it. The envelope
therefore excludes nothing. It only converts a height demand into a budget of
odd steps.

## An unconditional cap for the minimum

`HeightCap.cycle_min_cap`: a nontrivial ordinary cycle whose values are all at
least `m`, with `o` odd steps in the lap, satisfies

    m ≤ o · 4^(o−1).

Proof: `cycle_ratio` gives `3^o < 2^k`, so `(3^o + 1)·m^o ≤ 2^k·m^o ≤ (3m+1)^o`
by `cycle_bound`; the crude binomial estimate `(u+1)^o ≤ u^o + o(u+1)^(o−1)`
with `u = 3m` leaves `m^o ≤ o·(3m+1)^(o−1) ≤ o·4^(o−1)·m^(o−1)`. The bound is
attained at the trivial cycle (`o = 1`, `m = 1`). This is the crude,
Diophantine-free version of Crandall's `m(2^l − 3^n) < n(3+1/m)^(n−1)`
(Halbeisen–Hungerbühler, Lemma 8), which is already in the tree as
`Capacity.charge` and sharpened to `m ≤ t^16` in `Frequency.tall_min` under
`Range.LogBound`. Nothing new is claimed for the minimum itself; the point is
that no external estimate is needed, so the cap also holds below the ranges
where `tall_min` applies.

**The cap is sign sensitive, and that is the whole difference.** It uses
`3^o < 2^k`. The mirror lap through 5 has `k = 3`, `o = 2`, `3^2 = 9 > 8 = 2^3`;
the lap through 17 has `k = 11`, `o = 7`, `3^7 = 2187 > 2048 = 2^11`. The
hypothesis fails on both, as it must, and the proof stops at that step. The
*conclusion* happens to survive on both laps (`5 ≤ 8` and `17 ≤ 28672`), so
the mirror does not refute the statement, only the method: any argument that
reuses `cycle_min_cap` inherits the dependence on the sign of the `+1`, and
the control to record is the failing inequality, not a failing conclusion.

`cycle_lap_ceiling` combines the two: every value of a nontrivial ordinary
cycle obeys `2^o·(value + 3) ≤ 3^o·(o·4^(o−1) + 3)`, so

    every value of a nontrivial lap is below o · 6^o,

unconditionally and with no verified range. This is far weaker than the known
cycle bounds, but it is a closed-form ceiling on the **maximum**, where the
tree so far records only the lower bounds `M ≥ 3m+5` and `M > 3.005m`
([RANGE.md](../RANGE.md)). Eliahou's two-sided inequality
`log₂(3+1/M) < t/a ≤ log₂(3+1/m)` bounds `M` from below only.

## What this caps, and what it does not

Write `o` for the odd steps of the lap and `m` for the minimum. For a window
with `N` odd steps whose threshold is `C^N`, the envelope plus the ceiling
give `N·log₂(2C/3) ≤ log₂(entry + 3) ≤ 0.585·o + log₂(m+3)`.

| Hypothesis | Threshold at | Admissible `N` on a lap |
| --- | --- | --- |
| `dyadic_minimum` `4^N ≤ m` | minimum | `N ≤ 8 log₂ t` (unchanged; `tall_min`) |
| `minimum_count` `2^N 3^(N²) < m` | minimum | `N ≲ 3.2 √(log₂ t)` (unchanged) |
| [PeakRadical](../PeakRadical.md) `M ≥ 9^N` | window maximum | `N ≤ 0.227·o + 0.39·log₂(m+3)` |
| [PeakRadical](../PeakRadical.md) `M ≥ (36B·2^N)²` | window maximum | `N ≤ 0.048·o + 0.08·log₂(m/B²)` |
| [R19](../MOVING.md#whole-run-support) `x+1 ≥ 36B·2^(12n)` | run entry | `n ≤ 0.052·o + 0.09·log₂(m/B)` |

So the honest statement is weaker than the minimum-anchored rows: for a
threshold placed anywhere in the lap the cap is a **fixed fraction of the odd
steps of the lap**, not `O(log t)`. The fraction is `0.585/log₂(2C/3)`. It is
0.41 for `4^N`, 0.23 for `9^N` and 0.05 for `2^(12N)`. A threshold anchored at
the minimum keeps the logarithmic cap, because there the envelope contributes
nothing and `tall_min` does all the work.

Two consequences for screening:

* A window-threshold hypothesis can never be applied to a **whole** lap once
  `C > 3/2`, and for `C ≥ 4` not even to half of it. Any argument of the form
  "apply the window result at every position and add up" loses a constant
  factor before it starts, and for `2^(12N)`-type thresholds it sees at most
  one twentieth of the odd steps.
* On an escape the same inequality gives `N ≤ log(x_i + 3)/log(2C/3)`, which
  is satisfiable at every fixed `N` eventually, matching
  [ASSESSMENT](../ASSESSMENT.md#cycle-scope-of-the-window-prime-counts):
  escaping orbits pass every threshold. But the window length is still tied
  to the current height, so the forced prime counts cannot be collected
  faster than the height grows.

## Questions

Is there any upper bound on the **maximum** of a nontrivial lap in terms of
`t` alone, comparable to `tall_min` for the minimum? The ceiling here is
`o·6^o`, which is useless at the known period lower bound, and the only
other control is `M ≥ 3m+5` in the wrong direction. Such a bound would turn
every row of the table above into a logarithmic cap, and would be the
sign-sensitive input the window programme is missing.

Does `cycle_min_cap` have a counterpart for escape? Not by this proof.
`Core.no_drop_bound` gives the same product inequality `2^t·n^o ≤ (3n+1)^o`
for a start that has not dropped within `t`, but the cancellation used here
needs `3^o + 1 ≤ 2^t`, which comes from `cycle_ratio` and is exactly the
return condition of a lap. A non-dropping prefix has `3^o` above `2^t`, so
the step is unavailable and no height cap follows. The asymmetry is the same
one recorded in `conjecture_iff_split`: the product identity constrains
cycles through closure and says nothing about a high escape.
