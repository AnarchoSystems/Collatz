# Which information survives both observations?

Moved from Collatz/ on 2026-12-13 (consolidation): every result here is
an exact reformulation of escape or a sparsity statement, and none forces
a contradiction by itself. Namespaces are unchanged; import the modules as
`obstructions.observations.<Name>`.

[Observation.lean](Observation.lean) works on positive integers. Put
h(x)=floor(log₂ x), and observe h(x),…,h(T^t x). The other observation
is x mod 2^k. This is the shortcut map with one halving on odd inputs.

## What the general machinery predicts

* In a deterministic system with output, two states are behaviorally
  equivalent if every future observation agrees. See Rutten on
  [streams and automata](https://www.sciencedirect.com/science/article/pii/S0304397502008952).
  Refining a partition until it preserves selected properties is also
  studied as [strong preservation in abstract interpretation](https://www.research.unipd.it/retrieve/e14fb267-6a0f-3de1-e053-1705fe0ac030/published-paper-springer.pdf).
* The finest common deterministic information of two observations
  is obtained by connecting outcomes realized together. This is
  the support graph construction underlying [Gács–Körner common
  information](https://wupes.utia.cas.cz/2025/Proceedings.pdf#page=72).
  Here we use no measure or entropy assumption.
* The Collatz parity coding on 2-adic integers is classical. See
  [Bernstein and Lagarias](https://websites.umich.edu/~lagarias/doc/bernstein.pdf)
  and [Laarhoven and de Weger](https://www.sciencedirect.com/science/article/pii/S001935771300027X)
  on the finite De Bruijn graphs and their limit. A compatible family
  of finite residue classes need not come from a positive integer.

## Checked results for actual positive starts

**Common quotient.** Every function recoverable from either observation
separately factors through x mod 2^min(k,t), and that residue is
recoverable from both (`common`, `shared`). At t=0 the common quotient
is trivial. Each transition reveals exactly the parity decision by
whether h strictly decreases. This recovers the first t low bits by
the parity congruence. To prove maximality when k≥t, take x and y
equal modulo 2^t. Add the same 2^L to both for sufficiently large L.
Their k-bit residues stay unchanged. At each i≤t their heights now agree,
since the added term after i steps is 3^a·2^(L−i) with the same odd
count a, and the old endpoint fits below 2^(L−i). This gives a path
between the two inputs in the common-observation graph.

**Why deterministic lumping fails.** At t=h(x) the observed history
already isolates x among all positive integers (`isolate`). Any
deterministic quotient preserving h must be injective (`faithful`).
Indeed it would predict all these finite histories. This is a
restriction on exact prediction. It allows nondeterministic quotients,
delayed observations and maps that retain less than the full scale.

**A finite compression.** The t-bit residue plus the sum of the t+1
heights is an exact code for the entire history (`exact_code`). Among
starts with the same residue each observed height is nondecreasing
in x, so equality of sums forces equality term by term. Within one
initial binary scale the two heights at each time differ by at most
one, by the positive affine correction. The sums span at most t
increments (`compare`), hence at most t+1 alternatives per residue.
Each history fiber is an interval in one arithmetic progression
(`interval`). Intersect the interval with the next parity class, then
with the next height interval under the corresponding affine map.
No extra classes are needed to update the fiber.

The mirror also separates parity by the sign of the height change
(the odd step at 1 is stationary). For any fixed positive odd
translation, the odd step increases the state. Exact deterministic
prediction of binary magnitude therefore also leaks parity there.
This fact alone cannot distinguish the known adversarial cycles.

## Forget the initial scale

[Magnification.lean](Magnification.lean) asks about an intermediate
observation. Keep the changes in h but forget the initial height.
Call a length-t pattern from x liftable when arbitrarily large K admit
a positive y satisfying

    h(T^i y) = h(T^i x) + K      for all 0≤i≤t.

The y may depend on K and t. Its residue modulo 2^t must equal that of
x, since the changes still reveal parity. Define a_i as the odd count
through i steps and write

    P_i = 2^(i+h(T^i x)) / 3^a_i,
    Q_i = 2^i T^i x / 3^a_i.

**Exact finite decision.** `liftable_iff` says liftability is equivalent
to max P_i < 2 min P_i. Lean multiplies P and Q by 3^t, calling the
resulting integers edge and center. The real intervals [P_i,2P_i)
are constraints on a single initial magnitude after dropping all
additive corrections. Why does that approximate model give the exact
test? Adding 2^t j to x increases every Q_i by the same 2^t j. For
large K, any strict interval overlap allows a shift on that lattice
landing inside all the rescaled intervals at once. If P_i > 2P_j,
`limit_shift` bounds 2^K by the scaled center at i. Equality is
impossible since the odd parts would agree, forcing equal odd counts.
Across a purely even stretch the quantity i+h(T^i x) is constant.

**Infinite consequence.** `eventually_liftable_iff` proves

    x escapes  ↔  for every t, all sufficiently late length-t
                   windows of the orbit of x are liftable.

For fixed t, every start at least 2·6^t suffices. The common binary
factor of the scaled edges then exceeds the possible discrepancy
between centers. Conversely, for a cycle of length d with a odds,
2^d > 3^a. Repeating the cycle 3^a times already forces the edges
to vary by a factor at least two, and this obstruction recurs forever.

This equivalence is a diagnostic. Proving that every start has some
fixed window length with infinitely many failures would itself exclude
escape. It does not show that the length exists. Also, the repeated
cycle argument detects the trivial cycle just as well as a bad cycle.
The mirror cycles have the reversed multiplier inequality. Their edge
ratios drift in the opposite direction and still leave a factor-two
band. They cannot supply arbitrarily large shifted copies either,
since the additive error is bounded on any fixed window.

## Count odd events, with no bound on intervening halvings

[OddWindows.lean](OddWindows.lean) strengthens the quantifiers.
`odd_window_iff` says a positive start escapes exactly when, for
every fixed D, every sufficiently late window containing at most D
odd inputs is liftable. Use N=D·3^D+1. On a segment with minimum
at least N and d≤D odd inputs, the growth numerator relative to
the elapsed powers of two is at most (3+1/N)^d. By `separation`
this cannot exceed the first power of two strictly above 3^d.
The additive correction is positive, which controls the other side.
Checking every subsegment gives the simultaneous interval intersection.

**Uniform restriction on a hypothetical counterexample.** Lean checks
`counterexample` for D=305 from time zero, for escape and cycles alike.
Every state of a bad trajectory is at least 65536 by the verified
descent table. For this floor the repository's `pairs_485` and a
direct integer comparison give the required separation through 305
odd inputs. The estimate itself first fails at d=306, r=485.
That does not establish a trajectory realizing the failure.

Small controls, calculated with exact fractions on the initial
window, are below. The third column is the first time the interval
test max P ≥ 2 min P fires. For the other maps this tests the
power ratios only, since the Lean liftability equivalence uses +1.

| Translation | Start | Steps | Odd inputs | Max, min indices |
| --- | ---: | ---: | ---: | --- |
| +1 | 1 | 5 | 3 | 5, 0 |
| +1 | 27 | 43 | 31 | 43, 2 |
| −1 | 1 | 2 | 2 | 0, 2 |
| −1 | 5 | 10 | 7 | 0, 10 |
| −1 | 17 | 17 | 12 | 0, 17 |
| +5 | 23 | 11 | 7 | 11, 2 |

A positive translation b costs b/N in place of 1/N. The small
factory example and the mirror controls do not meet the hypotheses.
For b>1 at a correspondingly larger minimum, bounded windows may
pass the same test. No exclusion of all factory cycles follows.

## The shortest obstruction is an approximation record

[Record.lean](Record.lean) gives a transfer rule. For a window of
length s starting at x let J=s+h(T^s x)−h(x) and d=odds(x,s).
Each even step contributes 0 to J and each odd step contributes 1 or 2.
The positive correction guarantees 3^d < 2·2^J. The only possible
obstruction points in the other direction.

* `window_iff` says a history is liftable exactly when **no**
  subwindow has 2^J > 2·3^d. Equality is impossible. The test only
  needs the sequence of contributions at odd inputs.
* Select any inclusion-minimal violating window (`Critical`). Each
  nonempty proper prefix with e odd inputs has clock jump b satisfying
  3^e < 2^b < 2·3^e by `cut`. Thus b is fixed by e. Neither an even
  first step nor an even last step can belong to a minimal violation.
* Write r=J−1 for the full window. Then 2^r > 3^d and for **every**
  0<e<d and 2^b > 3^e we have 2^r / 3^d < 2^b / 3^e.
  This is `best`. The proper suffix after e odd inputs must itself
  be below the threshold. Cancelling its powers gives the strict
  comparison. In particular at d>1 the comparison with e=1,b=2
  forces r to be the smallest possible upper exponent.
* `cycle_record` proves that every nontrivial ordinary cycle contains
  such a window, possibly over multiple laps, with d≥306. These are
  odd events in a window, **not** a new lower bound on least period.
  For an escape a minimal violation need not exist. Any that recur
  arbitrarily late must have unbounded odd counts by `odd_window_iff`.

The first upper records at d≥306 are (306,485), (971,1539),
(1636,2593), (2301,3647), determined by direct integer comparison.
To reproduce, for each d from 1 upwards compare
2^bit_length(3^d) / 3^d to the smallest ratio so far by cross
multiplication. This short list is computational, not an input.
The mirror's negative correction can cause a violation of the
**lower** bound instead. At +5 the sign remains positive, but the
verified floor for the ordinary map does not transfer.

## One fixed start

[Ceiling.lean](Ceiling.lean) changes the quantifier order. Say x is
Full if **every** finite initial height history lifts to arbitrarily
large scales. The lift may depend on the horizon. For positive x,
`full_iff` proves that this happens exactly when, at every cut z of
the orbit, writing y = T^t z and a for the number of odd inputs,

    2^t y / 3^a ≤ U(z) = 2^(floor(log₂ z)+1)     for every t.

In fact `Full.margin` improves y to y+1 and ≤ to <. Hence a Full
orbit cannot visit even one Mersenne number. Full implies escape.
The earlier escape criterion allows the starting time to depend on
the horizon, so its converse gives no Full suffix.

Why does a tiny strict excess matter? The normalized value on the
left never decreases. If it exceeds U at time t, its ratio to U is
at least (B+1)/B with B = 3^a U. Choose 1 < 2^k/3^d ≤ (B+1)/B
using the powers lemma. Integrality forces 3^d ≥ B, so the orbit
attains odd count d at or after t. At that time the clock crosses
the threshold for Over. This is `detect`. The reverse direction
just rounds y down to a power of two.

For the margin, the normalized (y+1) is also nondecreasing. Its
difference from normalized y tends to zero by multiplier divergence
on escape. Equality with U cannot persist since the denominator 3^a
is odd while the factor 2^t eventually contains more twos than U.
This uses the ordinary positive correction. For the mirror the
normalized y decreases, so the bare upper test would accept even
the 5 cycle. For positive b the same monotonicity works with y+b
for the shortcut 3y+b map, but the infinite margin argument needs
multiplier divergence and gives no exclusion of escape by itself.

## When the mirror becomes necessary

[Shadow.lean](Shadow.lean) and [Complement.lean](../../Collatz/Complement.lean)
give a restriction on the other branch. Suppose z+u=2^h, u positive.
Write M for the mirror and a for the number of odd inputs before s.
Through s≤h the two parity words agree and

    2^s (T^s z + M^s u) = 3^a 2^h.

Thus if the right side is the scaled binary ceiling of z, a Full
orbit must have M^s u > 1 for every such s (`Full.avoid`). In the
opposite direction consider the event Cross(z,u) that normalized
growth from z ever strictly exceeds z+u. It transfers **exactly**
to Cross(T^s z,M^s u) for each s≤h, since the reflected distance
prevents an earlier crossing. This transfer needs no growth assumption.

Now suppose the [backward values](../../Collatz/CENTERED.md) are bounded by B at
all cuts, equivalently there is uniform doubling for some window W.
This is a special escape hypothesis. The Lean theorem `dichotomy`
gives two alternatives.

* Some suffix is Full.
* A **single positive u** gives infinitely many visits z=2^h−u
  with Cross(z,u), with h unbounded. For all s, 2 M^s u ≤ B.
  The mirror from u enters a cycle by time floor(B/2)+1.
  It also satisfies the very same W-step doubling test (`Visits.doubles`).

Indeed, `Centered.balance` at a crossing forces the backward value
to exceed 2u−1. By transfer the same cost applies to every reflected
distance through h. The bound leaves finitely many possible u, so
one recurs. Escape lets us pass every finite length on that same u.
In particular the initial h parity bits then agree with an eventually
periodic mirror word with fixed preperiod and period.

For the known mirror starts 1, 5 and 17 the necessary costs are at
least 2, 20 and 272 respectively (`control_cost`). All three pass
some uniform doubling test. Nothing here rules out widely spaced
visits or forces one of these three cycles to be selected. An ordinary
cycle fails the uniform hypothesis. On positive 3z+b the complementary
identity pairs it with 3u−b wherever the mirror stays positive, but
the cost calculation here uses the unit correction. Arbitrary single
finite shadows exist just by choosing 2^h−u as the initial value.

## Separation of crossing origins

Call z a crossing origin if Below(z) fails. This concerns the entire
future from z. A crossing may only be detected much later.

[Spacing.lean](Spacing.lean) proves `sparse_crossings` **unconditionally**
for any escape. For each L, sufficiently late crossing origins are
either separated by no odd inputs at all, or by more than L odd inputs.
The exception is necessary for the argument since halving leaves the
normalized ceiling unchanged. Group origins by cumulative odd count.
Between successive distinct groups there are increasingly long runs of
odd counts whose every cut stays under its own ceiling forever. This
strengthens fixed window control in a different direction. On a
positive cycle every cut crosses, by repeating the lap with multiplier
below one. On the mirror the normalized values never cross upward.

Here is the quantitative version. Say Tight(x,D) holds when
2^s T^s x / 3^odds(x,s) ≤ (1+1/D)x for every s, with D positive.
If x and T^t x are crossing origins, put a = odds(x,t) and
j = t + floor(log₂ T^t x) − floor(log₂ x). Then `close_clocks` gives

    D |3^a − 2^j| ≤ 3^a.

Indeed both 3^a U(x) and 2^t U(T^t x) lie between 3^a x and
(1+1/D) 3^a x. Their difference is U(x) times the power gap.
For a positive the gap is at least one. On an escape after the
initial multiples of three, the earlier product estimate in Growth
gives D = 2^k whenever **all** future states are at least 2^(900+100k).
This proves sparsity. Under the uniform backward bound B we can take
D = floor(x/B) instead.

The Lean statements `escape_spacing` and `uniform_spacing` assume
PowerGap(C), the estimate 3^a ≤ C a^8 |3^a−2^j| for a positive.
Thus D ≤ C a^8. The following justification for existence of C is
on paper only. [Siefken, Proposition 31 quoting Rhin](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf#page=27)
gives |a log 3 − j log 2| ≥ max(a,j)^(-7.616) for large height.
If 2^j/3^a lies outside [1/2,2] the relative gap is at least 1/2.
Inside that interval j ≤ 2a+1 and the absolute logarithm of the
ratio is at most twice its distance from one. Increase C to absorb
the finitely many remaining pairs. No explicit threshold is assumed.

This still allows infinitely many increasingly sparse origins, and
an escape with a Full suffix has none there. A contradiction based
only on separation would require an independent source of frequent
crossings. Neither the mirror nor arbitrary positive additive constants
supply that source.
