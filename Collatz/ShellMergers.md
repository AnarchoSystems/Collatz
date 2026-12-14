# Synchronous mergers above a common floor

[ShellMergers.lean](../optional/sieve/Sieve/ShellMergers.lean) works in
Std. Fix m ≥ 8, t ≥ 1 and a common endpoint y. Count distinct starts
x in [m,2m) such that

    run x t = y,    run x i ≥ m for 0 ≤ i ≤ t.

This is `ShellMergers.Path m t y x`. Paths can dip below their own
starts and can meet before time t. We put no restriction on y or
on intermediate maxima. Write N for the number of selected starts.

## Checked results

* For t ≤ m the odd input counts through the t steps are identical
  (`same_count`). Any two starts x ≤ z satisfy
  (3m−t)(z−x) ≤ tx < 2mt (`gap` and x < 2m).
* For every t ≥ 1 the diameter is strictly below t. The starts are
  odd, hence N ≤ floor((t+1)/2) (`strict_diameter`, `odd`, `packing`).
* For every integer h with 1 ≤ h ≤ t < 2^h,

      10 · 28^h N ≤ 9 · 55^h.

  This is `population`, with h written as k+1.

### Why the starts are close

Write A = 2^t y and P = 3^a where a counts the odd inputs from x.
The [affine identity](Normalized.lean) gives A = Px + C for correction
C ≥ 0. [Capacity.charge](Scale.lean) gives 3mC ≤ aA ≤ tA. Therefore

    Px ≤ A,    (3m−t) A ≤ 3m Px.

For t ≤ m this puts A in [mP,3mP). These half-open intervals are
disjoint for distinct powers P of three. Consequently P is common
to all starts. Now use Pz ≤ A with the second inequality for x
and cancel P. This yields the gap bound and z−x < t. For t > m
the whole shell already has diameter less than t.

### Why there are few starts

An even x would halve below m immediately. All selected starts
therefore fit among the odd numbers in a single block of 2^h
consecutive integers. The proof indexes them from the least start
by half their difference from it.

The two [Core.lean](Core.lean) inputs, with natural arguments, are

    weight_bound (n k : Nat) (h : Stays 8 n k) :
      (28^k)^2 * run n k ≤ (weight n k)^2 * n
    mass (a k : Nat) :
      total (fun n => weight n k) a (2^k) = 55^k

Here `total` sums over consecutive integers starting at a.
Because x < 2m and the endpoint at step h is at least m, we have
(28^h)² ≤ 2 weight(x,h)². Hence 70 · 28^h ≤ 99 weight(x,h)
using 2 · 70² ≤ 99². In a block beginning at an even integer,
the even starts contribute 20 · 55^(h−1) exactly by halving.
The odd starts therefore carry 35 · 55^(h−1) (`odd_mass`).
Summation gives the displayed population bound.

## Size comparison on paper

Take h = floor(log₂ t)+1. The weighted estimate grows as
O(t^log₂(55/28)) with exponent about 0.974005. Its practical
advantage over packing starts late. At t = 2^h−1 the ratio of
the real-valued weighted bound to the packing bound is
(9/5)(55/56)^h, first below one at h = 33. At the other end,
t = 2^(h−1) with h ≥ 2, the ratio is (18/5)(55/56)^h, first
below one at h = 72. Within each such range the packing bound
increases weakly. These crossovers compare the two displayed
counts. The sharper gap estimate can further reduce the count
when m is much larger than t.

## Controls and scope

`ordinary`, `mirror` and `translations` check the following
trajectories, including their floors.

| Odd branch before halving | m | Starts | t | Endpoint |
| --- | ---: | --- | ---: | ---: |
| 3x+1 | 42491 | 83835, 83839 | 27 | 80669 |
| 3x−1 | 3077 | 5121, 5125 | 25 | 6568 |
| 3x+5 | 25831 | 50951, 50971 | 27 | 49051 |
| 3x+47 | 34363 | 53417, 53511 | 27 | 51568 |

The mirror has A < Px in this example. For a positive translation b,
A = Px + bC so the loss in the lower coefficient is bt. The +5
example violates (3m−t)(z−x) ≤ 2mt and the +47 example even
has z−x > t.

The weight summation itself has a wider scope on paper. The binary
pairing behind mass uses odd translation, and halving gives the same
even contribution. The one-step weight inequality survives on the
mirror and for +b above 8b, by substituting the odd step. The diameter
argument supplying the short interval is a separate input. The
checked population theorem concerns the ordinary map only.

The bound applies to finite paths inside any basin. It permits
nontrivial cycles and does not exclude escaping trajectories.
[NearBudget.depth_cap](NearBudget.lean) counts arrivals at varying
times under a separate hypothesis that no two paths ever merge at
a common time. This result allows such mergers but requires a
common observation time, a shell and a floor.
