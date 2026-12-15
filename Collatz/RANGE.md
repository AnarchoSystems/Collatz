# The order of cycle states

[Range.lean](Range.lean) checks an unconditional restriction. For any
positive nontrivial ordinary cycle let m and M be the least and greatest
states, including the even ones. Then M ≥ 3m+5. The proof does not
assume a least period or an upper bound on the number of parity blocks.

Suppose M≤3m. The minimum is odd and the maximum even. Odd inputs
are below 2m and even inputs at least 2m. All images of even inputs
lie below all images of odd inputs. Thus T(M), T(m) are adjacent in
the sorted set of cycle values. Two adjacent states with the same
parity map to adjacent states in the same order. Every cycle state
has a predecessor in the set, so none can slip into the gap.

Follow this pair for i steps with j odd steps up to the first parity
difference. Such a difference exists because equal parity blocks
force congruence modulo powers of two. At that cut the lower member
u is odd and the upper v even. They must map to M and m respectively.
Writing d=v−u gives

    4 (T(m)−T(M)) = 3d+1,
    2^(i+2) d = 3^j (3d+1).

Hence 3^j divides d. Put d=3^j z. Then (2^(i+2)−3^(j+1))z=1.
By `Invariants.unit_denominator`, i=j=0 and z=1. This gives m=1, M=2.
For larger cycles M>3m, and the maximum comes from an odd input,
so 2M ≡ 1 mod 3. Since M is even and m odd, M−3m ≥ 5.

## Controls

* The cycle through 1 has m=1, M=2, exactly the exceptional case.
* The mirror cycle through 5 has m=5, M=10, verified by `mirror_test`
  and `Mirror.cycle_5`. The signed equation has −1 where the proof
  needs +1. The cycle through 17 reaches 136 and already passes the
  range test.
* At translation +5 the primitive cycle 23,37,58,29,46 fits inside
  [23,69]. The final product in the proof can be 5. This calculation
  by hand explains the use of translation one.

An escaping orbit has no maximum. A large range alone is compatible
with many possible cycles. The next question is how tightly M can
approach 3m from above as the minimum grows.

## The surplus has a large power of two in its predecessor

[Band.lean](Band.lean) checks `Range.surplus` and `Range.square`.
Write R=M−3m for a nontrivial ordinary cycle. Some k≥1 satisfies

    2^k divides R−1,       m ≤ 2^k R.

In particular m ≤ R(R−1). For two distinct states x<y in the band
3m≤2x,2y≤M, let i be their first differing parity time. Their
difference is divisible by 2^i. Write N=2^(i+1), A=3^a where a is
their common odd count up to that time. The odd state at the split
is at most 2M/3, and the even state is at least 2m. The ordinary
affine error estimates therefore give

    9Am ≤ 2NM,      2Nm ≤ A(M+N).

Since N≤2(y−x)≤R, comparing 3A with 2N gives m≤NR. In the case
2N−3A=1, use the unit denominator lemma to get N=2. Apply this
argument to x=T(m), y=T(M). Their doubled difference is R−1.
This argument uses `wide` to put the two distinct images in the band.
It needs no Diophantine conjecture and has no implication for escape.
A [finite extension](LocalSurplus.md) applies to escapes on segments with no repeats and gives a growth estimate under a restriction on drops.

## One bit per 65 steps

[Branch.lean](Branch.lean) gives an unconditional coding bound.
Assume m≥65536 and 1000M≤3005m. For any q with m≤2^(65q),
the least shortcut period satisfies

    t ≤ 232 · 2^q.

The code records the following information about the initial state.

1. Choose one of 232 intervals. In units of m, subdivide [1,1.25)
   with width 1/180, [1.25,1.5) with width 1/144, [1.5,2) with
   width 1/120 and [2,3.005] with width 1/90, truncating the last
   interval. These use 45+36+60+91 bins. Two starts in the same bin
   have ratio at most 181/180 in either direction and distance <m.
2. For each successive block of 65 inputs, record one bit indicating
   whether any odd input lies in [1.9889m,2.0145m].

To see why it works, two starts with that ratio bound retain it as
long as their parities agree. At their first disagreement the even
input is ≥2m and the odd input is ≤2M/3. Hence both lie in the
indicated interval. No orbit can hit it twice in a block. Indeed,
for a return from x to y in s steps with a odd inputs, the affine
identity and the previously checked correction bound give

    3^a x ≤ 2^s y ≤ (1000/999) 3^a x.

Here the correction is at most a/(3m) times 2^s y. Lean checks the
power gaps for 1≤s≤64 and 0≤a≤64 by exact integer comparisons.
None is compatible with both endpoints in the interval. Thus the
two bits at the first disagreement differ. Equal codes imply equal
65q-bit parity words, so the distance is divisible by 2^(65q).
This forces equality and pigeonholing proves the period estimate.

This argument also bounds the length of a repetition-free piece of
a trajectory contained forever in such a strip. It gives no global
upper bound on the range of an escaping trajectory. The mirror has
a negative correction, so the ratio bound for two odd inputs can
increase. The +5 factory has a positive correction, but the small
cycle through 23 fails the size assumption and the correction charge
would need a factor of five.

## The range exceeds 3.005 times the minimum

[Ratio.lean](Ratio.lean) checks the following implication in Lean.
Given the external estimate LogBound, a nontrivial ordinary cycle
of the shortcut map must satisfy **1000M > 3005m**. The unaccelerated
map that sends odd x to 3x+1 has maximum 2M, since the shortcut
maximum comes from an odd input. This statement concerns cycles only.

**Checked without any external estimate.** Suppose M≤3.005m and let
t be the least period. The small-start check gives m≥65536 and
the existing cycle check gives t≥485. Taking q=1 in the coding
bound therefore forces m>2^65. Write a for the number of odd inputs
and d=2^t−3^a>0. The correction estimate gives 3md≤t·2^t.

* Through t=1856, the inequality 3^665>2^1054 forces
  a≤floor((665t−1)/1054). The kernel verifies at this upper exponent
  that 100000d>2^t for each t. This contradicts the correction
  estimate. Thus t>1856.
* Choose q with 2^(65q)<m≤2^(65(q+1)). Necessarily q≥3 since
  232·2^3=1856. By the coding bound,
  t^16 ≤ (232·2^(q+1))^16 ≤ 2^(65q) < m.
  The middle inequality holds at q=3 and improves at each step.

**External step on paper.** LogBound asks for 2^t≤t^15 d whenever
t>1856 and 3^a+d=2^t with d positive. This follows from the explicit
bound of Rhin quoted in [Siefken, Proposition 31](https://www.math.toronto.edu/siefkenj/homepage/papers/kc-minimality.pdf#page=27).
The positive difference Λ=t log 2−a log 3 is at least t^(-13.3),
since a<t. Hence d/2^t=1−exp(−Λ)≥Λ/(1+Λ)≥1/(1+t^13.3)≥1/t^15.
This also follows with the more conservative constant in
[de Weger's account](https://math.deweger.net/papers/%5B55%5DdW-Coll-NAW%5B2014%5D.pdf#page=7)
for positive a. The integer inequality is a hypothesis in Lean.
The final cancellation 3md≤t·2^t≤t^16 d contradicts m>t^16.

The obstruction to iterating this improvement is quantitative. At
larger M/m the interval of possible parity disagreements widens.
Short returns become possible and a single block bit can lose the
position of a disagreement. A proof for unrestricted cycles would
have to handle arbitrarily wide ranges.

## Allowing an arbitrarily high maximum

[Excursion.lean](Excursion.lean) keeps the coding argument even when
M is unrestricted. Assume m≥65536. For integers q,r≥0 with m≤2^(65q),
consider **all** starts x in [m,3.005m] with the following properties.

* The trajectory from x stays at or above m.
* In the next 65q steps there are at most r odd inputs whose outputs
  exceed 3.005m. Call these the exceptional steps.

There are at most 232 · 2^(2q+8r) such starts. This is the checked
theorem `population`, stated for arbitrary finite lists without
duplicates. It applies to different trajectories and also to starts
on one escape. No logarithm estimate enters the count.

Keep the initial bin and the earlier mark bit for each block. Also
write a list of exceptional positions in that block. Each position
costs eight bits, a continuation bit and seven for an index from 0
to 64. One zero ends the list. If the parities first disagree, the
odd input either triggers an exception or has output ≤3.005m. The
first case distinguishes the two lists. In the second case the two
inputs are both in the earlier narrow interval. Its no-return proof
uses only the lower floor, so their mark bits differ. Thus the same
modular reconstruction works across excursions of unrestricted size.

On a simple cycle of period t let H count states strictly above
3.005m. Summing the exceptions in all length-65q windows counts at
most 65q H by cyclic shift invariance. Each of the t−H low starts
either belongs to the counted population or costs at least r+1
exceptions. The resulting unconditional inequality is `excursions`.

    (r+1) t ≤ (r+1) 232 · 2^(2q+8r) + (r+1+65q) H.

Unlike the earlier period bound this allows arbitrarily large M.
If t≥464 · 2^(3q), taking r=floor(q/8) gives t≤1042 H (`fraction`).
An escape has no cyclic shift invariance for a finite sample. The
population bound survives, while this averaging argument needs
control of the sample endpoints.

## A positive fraction of the lap

[Frequency.lean](Frequency.lean) checks that **t ≤ 1432 H** for
every nontrivial ordinary cycle, where t is the least period and H
counts all shortcut states strictly above 3.005m in one lap. As in
the range theorem, the only external input is LogBound. The theorem
does not bound the longest gap between high states.

* Through t=2,000,000 no external input is needed. The kernel compares
  3^Q and 2^P with Q=190537 and P=301994. The ratio 2^P/3^Q lies
  strictly above 1+1/16000000 and at most 1+1/4000000. In particular
  (2^P/3^Q)^t ≤ 2 by the elementary powers lemma. Since 3^a<2^t,
  this forces aP≤Qt by integrality. If 2^t/3^a were within
  1+1/(2·16000000·P), raising this ratio to P would give at most
  1+1/16000000. Yet it is at least (2^P/3^Q)^t. The contradiction
  gives a lower bound for d/2^t, and 3md≤t·2^t gives m≤2^65.
  This is `finite_min`. Hence q=1 works, H≥1 by the narrow period
  bound and t≥485, and the excursion inequality gives t≤928+66H.
* Above that threshold, LogBound gives m≤t^16. Take the least q
  with m≤2^(65q), and r=floor(q/11). The checked `choose_width`
  gives 464 · 2^(2q+8r) ≤ t. For q≤6 the period threshold suffices.
  Otherwise t>2^(4(q−1)) by minimality, and
  9+2q+8r ≤ 4(q−1). Thus the population term uses at most half
  the lap, while r+1+65q≤716(r+1). The claim follows.

The mirror through 5 has H=0, below the size threshold and with the
opposite sign. For the mirror through 17 the states 55, 82, 61, 91,
136 and 68 exceed 3.005·17, so the frequency conclusion by itself
does not separate all mirror cycles. The +5 cycle through 23 has
H=0 and does not satisfy the correction estimate for unit translation.
For escape the proof of `population` remains available. The upper
bound on m from the period equation has no analogue supplied here.

The remaining issue is that frequent large excursions are compatible
with the cycle equation. A sharper argument would need to control
the joint distribution of state sizes and positions of odd inputs,
or restrict trajectories that spend most of their lap well above m.

## Changes of ternary band

[Level.lean](Level.lean) and [Prediction.lean](Prediction.lean) use
all bands [b·3^j,b·3^(j+1)) for a fixed floor b≥65536. The change bit
records whether the next state leaves its band, omitting direction.
Given the current parity, an exit goes up for odd and down for even.
No upper bound on the trajectory is needed.

For two starts in the same band within a factor 181/180, knowing
the change bits and one mark per 65 steps determines every parity
in those blocks. The mark records an odd visit near twice the lower
endpoint of **any** band. There is at most one such boundary visit
per block even with the band free to change, since powers of three
from the two endpoints simply shift the exponent in the gap test.
At a first disagreement with equal change bits both states must be
near that boundary. The mark resolves it.

More generally fix any Boolean function predicting the change bit
from the current band. Store the positions of the mistakes instead
of the change bits. The decoder learns successive band numbers as
it learns parities. The checked bound for q blocks with r mistakes
is 2q+8r bits in addition to the initial band and bin. This applies
both to cycles and to escaping tails staying above the floor.
The sign matters in the relative distance estimate for odd steps.
The bound does not itself force errors when the initial band is
unrestricted.

## A factor of three preserves almost all parity information

[Tracking.lean](Tracking.lean) gives a stronger theorem when the
direction of band changes is known. There is no lower size hypothesis.
Let x≤y and suppose that at every time from 0 through k the two
states are within a factor three of each other. The factor is inclusive,
and the common interval is allowed to move arbitrarily with time.

At every cut i, subtract the cumulative odd count from y from the
one from x. The answer is exactly **one if T^i x > T^i y, zero
otherwise**. To see the induction, equal parity preserves order.
A smaller even and larger odd would produce outputs farther apart
than a factor three. A smaller odd and larger even reverse their
order, and the extra odd input pays for exactly that reversal.

Sum the cumulative odd counts at times 1 through k. For the two
starts these sums differ by at most k, with the smaller start
giving the larger or equal sum. Hence knowing just the sum modulo
k+1 distinguishes all different parity words inside any such
observation. Equal residues force equality of every cumulative
count. In particular at most k+1 parity words can fit the same
moving intervals. The example 2d and 2d+1 shows that **the order
rule** fails at any larger fixed factor for sufficiently large d.
It says nothing about optimality of the word count.

For any k+2 distinct starts in a common interval of width less
than 2^k, some pair must therefore separate by a factor strictly
greater than three within k steps. Indeed equal words would force
congruence modulo 2^k. Applying this to consecutive states gives
`short_stay`. If 2m<2^k, no 2k+2 consecutive states can lie in
[m,3m] when the first k+2 are distinct. This applies to every
escape and to sufficiently long simple cycles.

The mirror can merge the pair 1 and 2, breaking the strict order
identity. Its 5 cycle can stay in [5,15] forever because it repeats.
The order proof also works on paper with any positive odd translation.
The +5 cycle through 23 likewise repeats too soon for short_stay.
This test controls finite pieces and does not settle either kind of
counterexample. The earlier unsigned change code still has a distinct
use because a change alone does not specify which direction was taken.

See [two-sided spacing](PowerSpacing.md) for a finite bound on the time until a large drop or a prescribed height.

## Counting upward crossings

[Crossings.lean](Crossings.lean) starts a trajectory at m>0, with
m<2^h. Suppose the first t inputs are distinct and all states
through time t are ≥m. Count U upward changes among the bands
[m·3^j,m·3^(j+1)). No growth or Diophantine assumption is needed
for `travel`.

    t < (2h + 4U + 7)(2U + 1).

No step can jump over a band. Hence there are at most 2U changes
in all, and the states stay below m·3^(U+1). Take k=h+2U+3.
Twice any state is less than 2^k. Every block of 2k+1 steps must
then change bands by short_stay. The claim follows by counting
disjoint blocks. Thus a nonrepeating escape, observed from its
global minimum, needs at least order √t upward crossings. They
may accumulate during one climb through many bands.

For a simple nontrivial ordinary cycle started at its minimum, the
number of downward changes equals U. The checked `cycle_travel`
gives **t < 100(U+1)²** under the same external LogBound used above.
For t>2,000,000 the checked bound is t<36(U+1)². Here m≤t^16
bounds the initial bit length in terms of √t. For smaller periods
the integer gap argument alone gives h=66 and the bound follows
from t≥485. Neither rising and falling through many bands nor
repeatedly crossing the same boundary has been excluded.

The mirror cycle through 5 has U=0 and t=3, consistent with the
numerical inequality. The cycle through 17 passes through bands
starting at 17 and 51. The small factory cycles do not have t≥485.
The minimum and period estimates use the ordinary map, beyond the
finite coding argument.

## Exits from one fixed interval

[Dwell.lean](Dwell.lean) works at **any** m, whether or not it is
the minimum. Choose k with 2m<2^k. Let P count the states of a
simple lap in [m,3m] and E count steps from inside to outside. Then

    P ≤ k+1 + k E.

Indeed among all positive integers in this interval at most k+1
can stay in it for the next k steps. This is the unconditional
`residents` bound for any finite list without duplicates. Every other
visit sees an exit within k steps. Each exit can serve at most k
visits. This argument also applies on an escape if exits up to k
steps past the sample are included. When m is the cycle minimum,
all exits are upward through 3m. Thus many visits to the bottom
interval force many separate trips, but a cycle could spend little
time there. The small mirror and factory cycles are consistent with
the estimate because their periods fit within k+1 at their minima.
