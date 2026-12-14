# A square surplus on finite segments

[LocalSurplus.lean](../optional/sieve/Sieve/LocalSurplus.lean) checks
the following with Std for the ordinary shortcut map. Write y_i for
the state at time i, including even states.

## Finite theorem

Suppose 0 < m, 4m ≤ 2^k, and y₀ through y_(2k+2) are distinct.
If all states through time 3k+2 lie in [m,3m+R], then

    m ≤ R(R−1).

This is `LocalSurplus.square`. There is no requirement that either
endpoint occur. For R>m the result is immediate. Otherwise
`Range.separation` applied to the first k+2 starts gives two states
H>3L by time 2k+1. The width is at most 3m < 2^k. Confinement of
the next states forces H even and L odd. Consequently

    3m+1 ≤ 2T(L) = 3L+1 ≤ H = 2T(H) ≤ 3m+R.

The middle inequality is strict by distinctness. This also handles
m=R=1. Put x=T(L), y=T(H). Their first parity disagreement occurs
at i<k. Put N=2^(i+1) and A=3^a for the common count a of earlier
odd steps. Matching parity gives N ≤ 2(y−x) ≤ R−1. At the split
only the two next images need confinement, through time 3k+2.
[The band comparison](Band.lean) now gives

    9Am ≤ 2N(3m+R),     2Nm ≤ A(3m+R+N).

The checked `LocalSurplus.witness` retains i<k, a≤i, the power bound
and both inequalities for reuse with sharper spacing estimates.

The integer argument from the private size lemma there gives
m ≤ NR. Its exceptional case 2N=3A+1 uses `Invariants.unit_denominator`.
The finite version localizes the split time and image bounds.

**Cycles.** This applies inside a simple lap long enough to supply
distinctness. For short periods use [Range.square](RANGE.md), which
works on a whole nontrivial ordinary cycle and also has a stronger
divisibility companion. Neither bound excludes all large cycles.

## Escape

`Drops n` requires y_i ≤ 3 y_j for every i ≤ j. If a positive
nonrepeating orbit has this property, `growth` proves

    4(r+1)² ≤ 2^k,   i ≥ 6r(3k+2)   imply   y_i ≥ (r+1)².

Given a tail floor m between j² and (j+1)²−1, j ≥ 1, some state in
the next 3k+2 steps (including the starting state) exceeds 3m+j.
Otherwise the square bound gives m ≤ j(j−1). From that high state
onward the new floor is at least m+ceil((j+1)/3). Hence six blocks,
overlapping by one endpoint, suffice to reach (j+1)². Iterate from 1.
The proposed nine blocks in #46 can thus be reduced to six.

`dichotomy` proves that every positive escape either has arbitrarily
late drops exceeding a factor of three or has one fixed suffix with
the displayed bound for every target. Choosing the smallest possible
k gives a lower bound of order (i/log i)² on that suffix, on paper.
The first alternative remains open. Even two consecutive halvings
already violate Drops. Avoiding 00 alone is weaker. For example
the parity string 0101010 has linear multiplier 27/128, and large
starts in that residue class drop by more than three. Counting all
00-free words gives Fibonacci growth and by itself yields a weaker
exponent log 2 / log φ < 2 via residue counting.

[The window problem](https://github.com/AnarchoSystems/Collatz/issues/39)
compares rises and falls against a fitted exponential over a finite
window. Drops alone allows a large rise and imposes no common slope.
The square theorem uses neither an exponential fit nor a slope.

## Controls and extension on paper

The mirror through 5 repeats after three steps. The mirror cycle
through 17 has seven odd inputs and 11 shortcut steps, reaches 136
and returns. A window containing that whole cycle fails confinement
when m=17 and R≤m. Small +5 cycles such as 23,37,58,29,46 fail
distinctness. For the mirror 2T(L)=3L−1 loses the positive margin.
Cycle repetition does not guarantee failure of distinctness in
windows shorter than a period.

For positive odd b the same pair comparison gives a weaker bound
for T_b, with the same time and size hypotheses,

    m ≤ (R+b)²(1+b).

Here are the changes. For R≤m, tracking still gives the pair H>3L.
Indeed, for two starts in order, as long as their states stay within
a factor three, the earlier smaller start has either the same odd
count and weakly smaller state, or one more odd step and strictly
larger state. Equal parity preserves the alternative. Opposite
parities can only put the odd input strictly below the even one
(otherwise the images differ by more than three), and then reverse
their order. The tally and parity-word argument of
[Tracking](Tracking.lean) is unchanged, since b is odd.
H is even and L odd as before, but 3L+b can exceed H. Both doubled
images lie between 3m and 3m+R+b. Each image is at most 4m by
confinement, and the difference is strictly below 2^k. Thus a split
still occurs before k by divisibility. Now N ≤ R+b. The affine
correction scales by b for a fixed parity word, so the first split
inequality is unchanged and the second becomes

    2Nm ≤ A(3m+R+b+bN).

If 3A>2N, the first inequality gives 3m ≤ 2NR. If 3A<2N the
second gives m ≤ A(R+b+bN) with A<N. Equality is impossible by
parity. This proves the weaker bound. Substitution of R−b for
R−1 in the ordinary theorem is unjustified.

[Pump.two_insertions](Pump.lean) has minimum x<b. At the certified
minimum the constructed b exceeds 2^l x for a word of length l≥4,
so the very first image exceeds 4x. In contrast
[Family.normalized](Normalized.lean) can keep every state above Lb.
Its constructed cyclic word consists of a prescribed prefix w, a run
of ones, a run of zeros and two final symbols. For L ≥ 2^(length w)
and a window at the true minimum m, k ≥ length w + 2. In that
construction both inserted runs are long (each at least four when
L ≥ 2, by the scale parameter L²+length w+count w+2).
Four consecutive odd steps grow by more than four, and three even
steps shrink by eight. Thus a window in [m,4m] can use at most
three consecutive ones and two consecutive zeros. It cannot traverse
either long run. Even crossing the cyclic join it has at most
length w + 2 + 3 + 2 steps, fewer than 3k+2. This check is for
the indicated parameters of the construction. No assertion about
every cycle satisfying the existential theorem is needed.
