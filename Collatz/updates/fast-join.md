# The cost of an early ordinary join after a separated climb

**Paper argument.** Can a directed implication such as those in
[PR 195](https://github.com/AnarchoSystems/Collatz/pull/195) be
discharged just by following both orbits? For a particular class
of high excursions there is a transition in the cost of doing so.
The proof below needs no asymptotic synchronization theorem.
Section 5 gives an additional conditional label result.

Use shortcut Collatz T, with odd step (3x+1)/2. Write log for log₂,
λ=log 3. Take fixed integers g≥0, h≥1, b,c and starts

    A=3^g t+b,   B=3^h A+c,    X≤t<2X.

Examples are (81t+2,729t+20), (t,729t+1) and (t,3t).
One may restrict t to any fixed nonempty set of classes modulo
an odd integer, in particular to units modulo 3.

Write M_i(y)=3^(odd count through i steps)/2^i. For C large let j
be the first date M_j(B)≥C. Call it a separated climb if

    M_i(B)≥1 throughout 0≤i≤j,    M_j(A)≤C^(1−η).

Here η>0 is a sufficiently small absolute constant. The condition
refers to the linear multipliers, measurable on a binary prefix.
At these clocks the affine errors are negligible for actual sizes.

## 1. Statement

There are constants ε,δ>0 such that, for sufficiently large X,
C₀≤C≤X^δ and s=floor(ε log X), the following hold.

* Θ(X/C) parameters have a separated climb with j≤s.
* Among these, the number with T^i(A)=T^k(B) for some 0≤i,k≤s
  is bounded below and above by

      c₁ (X/C) exp(−c₂ (log C)²/log X),
      c₃ (X/C) exp(−c₄ (log C)²/log X),                          (1)

  respectively, with positive constants.
* The lower bound still holds with simultaneous meeting and with
  the least ordinary joining height J satisfying

      CB ≤ J ≤ K CB.

  J is the least cap under which the starts connect using only
  reversible T edges. In these examples A's **entire** orbit misses
  every B-site through j, including the marked site T^j(B).

Thus for log C=O(√log X) a positive fraction join quickly. When
log C grows faster, the fraction tends to zero, even allowing
different meeting dates. For C=X^u with small fixed u>0 the extra
cost is a power X^(−Θ(u²)). No leading constant in the exponent
is claimed.

[Weaver 232, §5](https://rstation.ai/problems/collatz/papers/232)
gives the tripling excursion count, including the missed-mark
argument, and a prescribed-target conclusion up to an exponential
in √log X. We use that tilt and mark method. The new ingredient
here is the fast fusion estimate below, which also handles gaps
linear in the available time. Compare [Weaver 124, Lemma 2](https://rstation.ai/problems/collatz/papers/124)
for an upper bound on the probability of *nonfusion*.
[Lean Assurance Lab 355](https://rstation.ai/problems/collatz/papers/355)
studies the distinct question of permanent label disagreements.

## 2. A fast fusion estimate

In the fair binary experiment consider (z,3^k z+e) with k≥0,
e integral and z Haar uniform in the 2-adic integers. After each
step the unread digits parameterize both arms with odd strides.
Order by stride, writing U=|e|/3^k in the current coordinates.
Counted fusion means identical affine forms, i.e. k=0 and e=0.
For all large n with k+log(2+U)≤κ n, κ sufficiently small,

    c exp(−K k²/n) ≤ Pr(fusion by n) ≤ exp(−k²/(2n)).             (2)

The lower bound can additionally require that neither arm ever
has a prefix multiplier above an absolute constant through n.

Each new bit selects the lower-stride parity. The other parity
agrees or opposes as determined by e. The signed log₃ stride ratio
is a martingale with increments bounded by one, so the upper bound
follows by the maximal Azuma inequality. The next normalized offset
satisfies

    U' ≤ (3^p /2) U + 1,

where p is the lower-stride parity, also at a tie by either ordering.
This follows by applying the two affine steps and dividing by the
new stride ratio, swapping if necessary. Under any policy assigning
each bit conditional probability in [0.45,0.55], the conditional
expectation of √U' is at most χ√U+1 for
χ=(0.45+0.55√3)/√2<1. Likewise each arm's square-root multiplier
is a nonnegative supermartingale.

**Waiting for a change.** At gap l>0 the next j steps agree in
parity exactly when

    (3^l−1)z+e ≡ 0 mod 2^j.

Indeed equal parities strip one two from the difference at every
step; conversely congruence guarantees agreement. Until opposition
use fair bits. Thus the expected number of steps up to and including
the next opposition is ≤2+v₂(3^l−1)≤4+v₂(l). The last valuation
is 1 for l odd and 2+v₂(l) for l even, by factoring squares.
In particular the sum of these waiting bounds up to level m is O(m).

**A return from small gap.** We first prove a uniform positive
fair probability of fusion within N steps if k≤N^(1/4) and
log(2+U)≤N^(1/4), for large N. Burn floor(N^(1/3)) fair steps.
The gap is at most 2N^(1/3), and E√U is bounded from this date
onward by the contraction. If still positive, run the gap until
it hits zero or L=ceil(N^(9/20)). At oppositions this is simple
symmetric walk. Its chance of exiting at L is ≤2N^(1/3)/L.
Starting at a, expected visits to each interior level before exit
are ≤2a, by the gambler's ruin Green function
2 min(a,l)(L−max(a,l))/L. Hence the expected actual duration is
O(N^(1/3)L), by the waiting bound. With probability 1−O(N^(−1/10))
we hit zero by floor(N/2) and U there is ≤N^6, using Markov and
a union bound over dates for the latter.

Restart from this tie with budget floor(N/2). The offset hypothesis
holds again for large N. Stop halving once the budget is below a
large fixed threshold. The failure bounds sum geometrically backwards
and can be made <1/2 by choosing that threshold large. The final
tie has bounded integer offset, at most (twice the threshold)^6.
To see explicitly that the residual time suffices, order tied arms
by increasing constant term. At even offset choose both even to
halve it. At odd offset d≥3, two steps give (3d+1)/4 for d≡1 mod 4
by choosing the lower value 1 mod 4, or (3d−1)/4 for d≡3 mod 4
by choosing it 2 mod 4. At d=1 choose the lower value 4 mod 8.
Fusion takes O(log(2+d)) prescribed bits, within the final budget,
with a fixed positive probability. This proves the small-gap claim.

**Faster return.** Now burn floor(n/4) fair steps. For small κ the
expected square-root offset is thereafter bounded, also under the
bias below. With probability ≥0.95 the gap after the burn is at most
m=k+10 ceil(√n), by the signed martingale estimate. Until hitting
0 or 10m, bias each opposition down with probability (1+β)/2,
where β=Dm/n, D a large absolute constant. Choose κ small and n
large so β≤0.1. Stop biasing after floor(n/4) additional steps
regardless, and use fair bits otherwise.

Starting below or at m, the top exit probability is ≤1/10 by
supermartingality. Expected visits per level for the embedded walk
are ≤1/β: after departing, even on the whole line its return
probability is 1−β, by the biased ruin formula. The expected
duration without the time cap is therefore O(m/β)=O(n/D), so a
large D gives a fixed positive chance of hitting zero by n/2.
At that date U≤n^6 except with probability O(n^(−2)), again by a
union bound. The small-gap claim now gives a fixed positive chance
of counted fusion. We can demand bounded prefix multipliers as
well, by the two supermartingales and a sufficiently large cap.

The relative entropy of the controlled bits with respect to fair
bits is O(nβ²)=O(1+k²/n) by the chain rule. If the event has
controlled probability p and fair probability q, binary relative
entropy gives p ln(1/q)≤1+O(nβ²). This proves (2).

## 3. Producing the separation

Use fair low bits of t, tilted to give the B arm independent odd
probability 3/4. The likelihood ratio at each date i is M_i(B).
Let G be the signed effective gap, initially h, increasing by B's
odd bit minus A's. Under tilt, 3^(−G) and 1/M_i(B) are martingales.
Force two initial B odds, costing a fixed factor. The gap stays
at least one and the multiplier reaches 9/4. Thereafter the chances
of ever hitting zero gap or falling below multiplier one are at
most 1/3 and 4/9 respectively. Since the tilted log drift is
3λ/4−1>0, by concentration the crossing occurs by m=ceil(10 log C)
except with probability o(1). It cannot occur before
r=floor(log C/(λ−1)).

We need a gap of order log C, not just positivity. Up to the
first zero or level H=ceil(a log C) the embedded walk at oppositions
now moves up with probability 3/4. Expected visits per level are
at most two by the same return calculation. During agreements the
bits are tilted, but after v₂(3^l−1) forced bits each extra bit
of agreement fixes another digit and has conditional probability
at most 3/4. The expected waiting bounds still sum to O(H).
By Markov, choosing a small gives probability as small as desired
of taking more than r−2 steps to hit either boundary after the
initial two steps. After hitting H the chance of returning below
H/2 is O(3^(−H/2)). Consequently with tilted probability bounded
below, through the crossing G stays positive and ends ≥H/2.
Since M_j(B)<1.5C and M_j(A)=3^(h−G_j) M_j(B), this implies
separation for small fixed η and large C. Untilt at j for a lower
bound ≫1/C. The fair multiplier martingale gives the upper bound
1/C without any restrictions besides crossing.

## 4. Counting actual joins

Take ε fixed and small, say 1/1000, and δ sufficiently small in
terms of the preceding constants. Any fair experiment through s
bits transfers to integer t in the stated octave with error
O(2^s) in counts by residue classes, also with the odd modulus.

At a separated crossing, G_j≫log C. Any counted fusion by s must
erase this gap, of conditional probability ≤exp(−c(log C)²/s)
by (2)'s upper argument. An earlier fusion is impossible since
counted fusion persists. Any meeting at two dates ≤s without
identical slopes at those dates costs O(s² 2^s) starts in total:
on each binary cylinder two unequal affine slopes allow at most
one solution per date pair. Equal slopes require equal dates by
2-adic valuation, then equality gives counted fusion. This proves
the upper bound.

For the lower bound take the successful cylinders in §3. At j
the gap and log(2+U) are O(m+1), the latter by the offset recursion.
Thus (2) applies with n=s−j, giving the desired lower count and
bounded subsequent multipliers. Before crossing the gap is positive,
so both multipliers are O(C). The real values are therefore O(CB)
through meeting: the omitted additive term over l steps is at most
(3/2)^l, also when restarting at j. The marked value T^j(B) is ≥CB.

To force the lower height, discard parameters where A ever visits
the mark. On each crossing cylinder it is injective, with slope
of 2-adic valuation −j. For dates before L=floor(3 log X/4),
the same unequal-slope argument costs O(2^L) per cylinder by
summing over dates (at j use the fixed unequal slopes). Put all
starts and marks in I=[1,Y] with Y=O(CX). For later visits use
the first-return count from paper 232: from each z in T^L(I)
list its first visit to I, if any, and the next L−1 iterates.
Every later visit from I is covered by these lists. Indeed for
a visit at time l≥L take the last date in I at or before l−L
and start a list L steps after that date. Its first visit to I
is strictly after l−L unless it is at l itself.

Now |T^L(I)|≪Y 2^(−L/40)+2^L+(3/2)^L. Words with >0.6L ones
cost at most the first two terms by the binomial tail on complete
periods and one remainder. All other endpoints fit in this bound
by the affine formula. Multiply the short and long exceptions by
O(2^m) cylinders, including a factor L on the image count. This
is little-oh of the lower bound in (1) on decreasing δ, since at δ=0 the loss
exponent 3/160 is strictly positive and the added exponents are
O(δ+δ²). The same slack absorbs all earlier rounding costs.

Missing the mark implies missing every preceding site on B's path.
An ordinary path in a capped box forces a forward meeting in that
box before either orbit exits: the truncated functional graph has
one sink or cycle per weak component. Thus J≥CB, as required.

## 5. Optional terminal condition

One can additionally require both starts to belong to a fixed
eventual binary label of positive natural density (for example
the reach-one class given its positive density). This extension
uses the **external** uniform lifting estimate in
[paper 355, C1355 (1)](https://rstation.ai/problems/collatz/papers/355),
dependent there on C1332. For this statement omit the optional
odd modulus restriction or take classes modulo a fixed power of 3.

Indeed take the successful full s-bit cylinders before removing
mark visitors. At date s the common site runs through one residue
modulo 3^b' in a real interval of length V≥const·X/2^s. Here
b'≤s+O(1) from the affine slopes including the fixed trit restriction.
The enclosing interval has positive lower endpoint comparable
with V by the affine error bound, using as interval the image
of the full source octave. Take l=floor((log X)/4). Even l
successive halvings stay beyond any fixed exceptional sites.

For precision, the cited input says that after l steps from this
progression one can draw a fair word with p ones and choose a
uniform output on the interval scaled by 3^p/2^l in the residue
given by its affine translation modulo 3^j, j=floor(l/4).
The joint count and output error in TV is

    O_D(l² j^(−D) + exp(−c l) + 2^l 3^b' / V),

with b'≤l/100. This same approximation holds for the unrestricted
interval, since the low j trits in the model ignore the input
residue (discard p<j at exponential cost). The label is unchanged
through l steps, so its proportion on each cylinder is its natural
density plus o(1) uniformly. Summing and then discarding the same
negligible set proves the extension.

## 6. Arithmetic checks and limits

At C=8 the following examples have the indicated first multiplier
crossing and counted meeting. In each row the peak through meeting
equals the mark and the A orbit misses it, so J equals the mark.
These check the height mechanism only, outside the asymptotic
clock regime. Direct iteration takes each A to the 1-cycle.

| A | B | j | mark | meeting date | common site |
|---:|---:|---:|---:|---:|---:|
| 228341 | 2055071 | 8 | 17556416 | 63 | 47 |
| 1646 | 1199935 | 6 | 13668020 | 81 | 20 |
| 6821 | 20463 | 8 | 174824 | 26 | 1460 |

The waiting congruence and the gap argument also work for 3x−1
and 3x+5, since the added constant is odd. Elementary fusion at
bounded offsets needs attention: for +5 a difference coprime to
5 cannot disappear at equal effective count with identical initial
slopes, by reduction modulo 5. For the mirror, negation conjugates
the affine rules on the 2-adics, but positive reach-one labels
are different. The estimate gives no exclusion of another cycle
or escape. In particular late or absent meetings cannot be counted
as failed implications.
