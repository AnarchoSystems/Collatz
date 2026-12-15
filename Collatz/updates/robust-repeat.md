# Early parity windows after deleting boundedly many runs

**Paper proof (PR #186), conditional on (D)** of
[DistinctCorrections](../Shared/DistinctCorrections.md). In the window
form (8) of [excursion-repeats](excursion-repeats.md) §5, (D) relies on
the open small-sum input of #163. No Lean. The submission's finite
checks (two-run copying on 8-bit words, and the parity congruence for
starting pairs up to 500) were not reproduced. The charging inequality
(2) and the optimization in §4 were checked here.

Logs are binary, λ = log 3, β = λ − 1, T is the shortcut map and

    A = (1 + 1/√λ)² = 3.21955…

## Statement

Let x be an escaping positive orbit. For every 0 < a < A and every fixed
integer p ≥ 1 there is δ > 0 such that, for arbitrarily large k, the
following holds for **all** pairs of k-bit parity windows starting at
dates 0 ≤ i < j ≤ ak: one cannot keep more than (1−δ)k letters of each
window in at most p corresponding runs that match exactly and in order,
where every source run starts strictly earlier than its target run.
The gaps between successive runs may have different lengths on the two
sides, and overlap is allowed.

**Consequences.**

* At those scales, the mismatch set of any such pair cannot be covered
  by p − 1 intervals of total length < δk.
* Fix b and let r_b(k) be the shortest prefix that contains two distinct
  starts of k-windows at Hamming distance ≤ b. Then (take p = b+1)

      limsup r_b(k)/k ≥ 1 + A = 4.2195…

  Diagonally, there are scales at which the minimum Hamming distance
  among the first floor(ak)+1 windows tends to infinity.
* For edit distance ≤ b the exclusion holds for pairs with j − i > b.
  Adjacent windows always admit two edits.

A is uniform in p, but δ and the scales are not. For exact repeats
[excursion-repeats](excursion-repeats.md) (#185) gives the larger
constant 13/2. Unlike [local-repeats](local-repeats.md) (#170), there is
no restriction to clock neighbours. Unlike
[unequal-islands](unequal-islands.md) (#187), the windows need not be low,
but the input (D) is used.

## 1. Limits

Assume the statement fails for (a,p). Then at every large k some pair
loses o(k) letters. Fix 1/A < c < 1/a. For each positive rational u take
witnesses at k = floor(cun) for scale n. Along a diagonal subsequence,
log x_t / n at time t/n converges locally uniformly to h ≥ 0, with
h(0) = 0 and secant slopes in [−1, β]. The scaled starts converge to
i ≤ j with j ≤ acu < u, the length to l = cu, and the run endpoints to a
partition of [0,l]. Equal parity steps give equal limiting increments,
and the gaps cost o(n). Hence h(i+r) − h(j+r) = h(i) − h(j) on [0,l],
and one copy, starting at t ∈ {i,j}, is weakly higher throughout.

**The higher copy stays positive.** If h(t+r) = 0 for some r < l, both
heights vanish there. Take a limiting run that continues to the right
of r. At scale n the two suffixes agree for a linear number of steps.
The two starting states are distinct, by escape and strict precedence.
Their difference is multiplied by 1/2 or 3/2 at each agreeing step, so
it is divisible by 2 to the number of agreeing steps. This contradicts
heights o(n).

## 2. Charging to the uncovered past

Mark the union of the open target intervals (j, j+l) over the chosen
witnesses. Let S(v) be the marked measure below v, and F(v) = v − S(v).
On each component (s,z) of {h > 0},

    v − s ≤ λ F(v)        (s < v ≤ z, v finite).                     (1)

**Proof.** For s < w < v, approximate S(v) from below by finitely many
clipped target pieces and trim their overlaps. Each piece is an exact
translate by a lag d > 0. Replace d by its least multiple D ≥ ρn,
dropping fewer than ρn letters, and cut into chunks of length ≤ D. Each
chunk then copies a range ending at or before its own start. Trace the
copies back to uncovered letters. This needs boundedly many cuts,
including one at floor(wn). The interval [wn, vn] is then tiled by
boundedly many words whose distinct lengths sum to ≤ (F(v) + 2ε)n.
Heights there have a positive linear floor, and each correction is
≤ 3^length, so (D) gives v − w ≤ h(w) + λ(F(v) + 2ε). Let ε → 0 and w ↓ s.

Apply (1) at the end of the **higher** copy, which lies in a component
with s ≤ t. Since t + l ≤ j + l and (j, j+l) is fully marked,

    l ≤ t + l − s ≤ λ F(t+l) ≤ λ F(j+l) = λ F(j).                    (2)

The whole target is marked, so the number of cuts p does not enter the
constant.

## 3. Optimization

Put m = inf_{v>0} S(v)/v. By (2), m < 1. The infimum is approached at
unmarked dates, because S(v)/v is nondecreasing on marked components and
a component starting at 0 would give ratio 1. At an unmarked v, take
rational u ↑ v. Then j + l ≤ v, and (2) gives
l ≤ λ(j − S(j)) ≤ λ(1−m) j. Hence

    S(v) ≥ S(j) + l ≥ l·m/(λ(1−m)) + l,

and l → cv gives m ≥ c(1 + m/(λ(1−m))), so m > 0. Therefore

    1/c ≥ 1/m + 1/(λ(1−m)) ≥ (1 + 1/√λ)² = A,

by Cauchy–Schwarz. This contradicts c > 1/A.

## Controls and open obligations

* **Mirror and +5.** A fixed translation changes the correction costs
  by O(1) per tile, so escaping positive paths obey the same bound. No
  sign separation.
* **Cycles.** These repeat at bounded lag and lie outside the escape
  hypothesis.
* **Open.** (i) The small-sum input behind (D). (ii) Nothing forces
  early approximate copies on an escape at every scale. That converse
  would be needed for any descent argument. (iii) δ and the onset are
  ineffective.
