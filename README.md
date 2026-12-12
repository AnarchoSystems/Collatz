# Collatz in Lean 4

**The conjecture is not proved here, and this project is no longer active.**

## Status

This started as an experiment: seeing how far a long collaboration with
an AI model (Astra 6.3, with reviews by Claude) could push the Collatz
conjecture in Lean. It was fun. The result is a sizeable body of
machine-checked characterization work. It does not prove the conjecture,
and it does not contain a credible route to a proof.

The author's view is that the sensible strategy now is to wait.
Frontier models have reportedly produced major results in number theory
recently, and stronger systems are presumably not far off. It seems
better to let one of those try, or simply laugh at the problem, than to
keep grinding here. The work stays public in case someone finds it useful.

## What is here

Run `bash check.sh` with the pinned Lean 4.36 toolchain and Std to build
everything and print the axiom audit (`scripts/Audit.lean`). No Mathlib
is needed. Every audited theorem uses at most `propext`,
`Classical.choice` and `Quot.sound`. There is no `sorry`. The original
snapshot is the first Git commit.

The results fall into four groups. Details for each are in the sections below.

1. **Unconditional structure.** If one counterexample exists, there are
   many. Every arithmetic progression contains at least s³ of them up to
   Cs⁴ (`Forest.bad_in_progression`), and they also turn up in short
   intervals (`Routes.shell`). Arbitrarily long blocks of consecutive
   starts can be made to merge (`Translate.block`). Other results bound
   the first return to equal slopes (`Return`), constrain the least
   counterexample and the first bad pair (`Exit`, `FirstPair`, `Gaps`),
   and give an inverse-tree root of bounded size (`Forest.bounded_root`).
2. **Reductions to an open step.** Each of these proves that Collatz
   follows from some statement X, and most also prove the converse. In
   every case X has turned out to be essentially as hard as Collatz
   itself:
   `Boundaries.neighbors_iff`, `Forest.tests_iff`, `bounded_gaps_iff`,
   `FirstPair.quarter_iff`, `Distinct.distinct_iff`, `ThreeWindows.three_iff`,
   `Energy.of_control`/`of_outside`, `Tilt.transfer_iff` and
   `Distribution.logarithmic`. Some of them also assume a density
   hypothesis: `LogGap.log_iff`, `Compression.packet_iff`,
   `Balanced.balanced_iff` and `TopBit.top_iff`.
3. **Obstructions.** These show why particular strategies cannot finish
   the proof:
   - The neighbour test cannot succeed with short observation times
     (`Horizon`, `SquareRoot`). The square-root rate is sharp up to
     constants (`Coupling.sharp`).
   - Meeting deadlines fail (`Delay.delayed`), and early meetings are
     exponentially rare (`TopDelay`).
   - Fully flagged translated blocks exist (`Tilt.exceptional`).
   - Bounded waiting cannot connect the whole sequence (`Cut.frequent`),
     and short orbit segments cannot cover the fresh indices
     (`Fence.excess`).
4. **Comparisons with the 3n−1 map.** `Mirror.lean` copies several
   arguments with only the map changed, and they still compile for 3n−1,
   which has nontrivial cycles. `Mirror.Tail.eventually_fails` and
   `Distribution.mirror_rejects` show that a proposed certificate
   correctly fails for 3n−1. Three approaches aimed at the sign that
   separates the two maps were each closed by a Lean counterexample
   (`Reflection.reflect`, `Correction.survives`,
   `NearReturn.any_pattern`). See the section on those attempts at the
   end of this file.

### Lessons for anyone continuing

* Every averaging argument over higher binary digits gives an
  "almost all starts" statement, at about the strength of Tao's 2019
  result. Collatz needs a statement about every start, and nothing here
  closes that gap.
* Under 3n−1, about two thirds of the starts below 2^18 end in one of
  its two nontrivial cycles, the ones through 5 and 17. This was found
  in a short computation during review. `python3 scripts/colourings.py`
  prints related samples. Many statistical arguments, including the higher-bit
  averaging bound `Tilt.average`, appear to apply to that map equally.
  Before formalizing a new reduction, check what it says about 3n−1 and
  find the step where the sign matters.
* Do not count a new "Collatz holds if and only if X" result as progress
  unless X comes with a real estimate. The repository contains many
  reformulations of this kind and none of them got closer to a proof.
* `Collatz/Distant.lean` is an unfinished variant of the coupling
  argument from the last session. It compiles, but it is not in the audit.

## Main result of the backward argument

Fix an arithmetic progression r + dj with d positive and j ranging over
the natural numbers. If even one positive integer fails to reach 1, there
is a positive integer C such that **for every s, at least s³ distinct
positive terms of this progression up to C s⁴ fail to reach 1**.
The constant can depend on the progression and the counterexample.

The formal statement is `Collatz.Forest.bad_in_progression`. It applies
both to a divergent trajectory and to a nontrivial cycle. The construction
also works unconditionally for the set of starts reaching any fixed target
coprime to 3, including 1.

## Proof outline

1. **Steering residues** in `Progressions.lean`. For a given progression,
   a single time bound T works for every target m coprime to 3. There
   is some member of the progression that reaches m in at most T shortcut
   steps. Both the member and the time may depend on m. The proof removes
   powers of 2 from the modulus using the affine iterate formula. On the
   factor coprime to 6, two available maps act as 3x+1 and 3x+2. Iterating
   the first around a period and changing the last step translates by one.
   The remaining powers of 3 are handled by lifting one ternary digit at a
   time. See `uniform_time`.
2. **Counting ancestors** in `BranchTable.lean` and `Forest.lean`. For every
   y coprime to 3, select four odd predecessors x of the form (2ᵃy−1)/3
   with 1 ≤ a ≤ 12. The kernel checks a table of weights W modulo 243
   and allocations p modulo 729. For each branch it checks

       (W(y) p)⁴ 2³ᵃ ≤ (10000 W(x))⁴ 27.

   The first two admissible exponents lie in [1,6]. Adding 6 to each
   gives the other two. The allocations sum to 10000. A request for k nodes assigns
   floor(k p / 10000) nodes to each child. The four floors lose at most
   three units, so counting three units per parent gives at least k/3 nodes. The inequality preserves the size bound in `Fits`.
   A nonperiodic root makes the four subtrees disjoint. For a periodic
   target the proof first selects an ancestor outside the cycle.
3. **Transport to the progression** in `progression_count`. A target y
   reached in at most T steps has a corresponding input at most 2ᵀ y.
   Each input accounts for at most T+1 different targets. These two
   constants change C and preserve the exponent 3/4.
4. **Finite tests** in `tests_iff`. For any fixed nonnegative integer a
   and any fixed progression, it suffices to find arbitrarily large k
   for which fewer than k^(3a) positive terms up to k^(4a+1) remain
   unresolved after some finite time. Taking a = 1 gives the cube
   threshold at fifth powers. A counterexample would violate the test
   for every k ≥ C, by putting s = kᵃ in the lower bound above.

## Remaining gap

There is no proof here that the finite tests pass for arbitrarily large k.
The earlier estimate in `Core.lean` counts starts that have yet to drop
below themselves. A start can drop and still join a hypothetical bad orbit.
That estimate gives no upper bound of the required size on starts that
never reach 1. The earlier analysis of individual orbits is in
`Growth.lean`, particularly `multiplier_diverges` and `obstruction`.

## Localizing the lower bound

The theorem `Collatz.Routes.shell` strengthens the count above. Fix a
target m coprime to 3, a progression r + dj with d > 0 and a positive
integer b. There is a C > 0 such that for every s > 0 and every N ≥ Cs⁴,
at least s³ distinct terms in the interval [N, (1+1/b)N] reach m.

* `Windows.lean` aligns the scale. A pigeonhole argument on normalized
  powers of 3 supplies ratios 2ᵉ/3ʲ arbitrarily close to 1 from above.
  The proof makes an inverse path with the chosen slope. It controls
  collisions by counting how many odd inputs precede an odd target.
* `Routes.lean` handles the progression without losing control of scale.
  For each progression there are constants J, L and H. For any time T ≥ L
  and any target m ≥ H coprime to 3, some term z reaches m in exactly T
  steps, with exactly J odd steps. The inequalities

      2^T (m − H) ≤ 3^J z ≤ 2^T m

  let the proof map a narrower interval into the desired interval.
  At a fixed time each start has only one endpoint.
* If Collatz fails, apply this result separately to 1 and to a target
  that never reaches 1. The theorem `two_basins` gives the same lower
  bound for both outcomes. The theorem `coalescence` allows a common
  target chosen separately for each test in a distant interval.

## Neighbor test

The main equivalence is `Collatz.Boundaries.neighbors_iff`. Let S(N,T)
count indices 1 ≤ j ≤ N for which the trajectory of 2j+1 has no point in
common with either neighboring trajectory (2j or 2j+2) in their first T
steps, including the starting points. Step numbers may differ.

Collatz is equivalent to the following statement. For every integer K > 0,
at every sufficiently large dyadic scale N = 2ⁱ, one can choose a finite
T such that

    K (1 + S(N,T))⁴ < N³.

Here is why few local disagreements would suffice.

1. Color each start according to whether it reaches 1. Let D(N) count
   changes between n and n+1 for 0 ≤ n < N. On binary subdivision, 2n
   has the color of n. On ternary subdivision, 3n+2 has the color of
   2n+1. Consequently differences from the parent color in both
   subdivisions are bounded in terms of D(3N).
2. If D(N)⁴/N³ tends to zero, the normalized cost of subdivision is
   summable with geometric ratio at most 7/8. The lower bound on both
   colors supplies a mostly converging binary cell and a mostly
   nonconverging ternary cell, with few mistakes at every required depth.
3. Choose powers of 2 and 3 that align their left endpoints to within
   a quarter of the smaller cell width. The overlap cannot have both
   colors in the required proportions. This proves `many_changes`.
4. The exact identity D(2N) = D(N) + 2I(N) counts the middle points of
   triples (2j, 2j+1, 2j+2) whose color differs from both neighbors.
   Such a point cannot meet either neighbor. The one extra index at
   zero accounts for the additive 1 in the score bound.

### Numerical check and gap

A separate numerical experiment for N = 32,768 gave the following counts.
These observations do not enter any Lean proof.

| T | Met neither neighbor | Odd starts still missing 1 |
|---:|---:|---:|
| 15 | 13,778 | 32,719 |
| 45 | 9,751 | 25,131 |
| 90 | 2,881 | 9,879 |
| 135 | 236 | 917 |
| 180 | 14 | 35 |

The unresolved step is a uniform upper bound for the neighbor test.
Increasing T at finitely many scales cannot establish the quantifiers in
`neighbors_iff`. A fixed nontrivial proportion of successful meetings
would also fall short of the required bound.

## How long the neighbor test must run

`Horizon.lean` proves a limitation on the time T in the neighbor test.
Write T = k+1. If N ≥ 8(k+2)2ᵏ, then

    N ≤ 3 T² S(N,T).

When N ≥ 81 T⁸ as well, the test fails even for K = 1. This only rules
out short observation times. The theorem permits later meetings.

For the proof, count odd steps on each of the three trajectories. Multiply
the two nonnegative leads of the middle count over its neighbors, taking
a negative lead as zero. Passing from a residue modulo 2ᵏ to its two lifts
flips all three next parity bits. The two leads therefore move together
or stay fixed, and their product cannot decrease on average. Where both
leads are positive, the affine trajectories have unequal slopes. For each
neighbor and each relative time offset, at most one input along a lifted
progression can give a meeting. Summing these bounds gives the result.

## The first return to equal slopes

For a positive integer H put k = (4H+1)H². In **every block of 2ᵏ consecutive
indices i**, at most a fraction 2/H have no time t between 1 and k+1
at which 2i and 2i+1 have accumulated the same number of odd steps.
See `Collatz.Return.return_bound`, `unbalanced_bit` and `balance_time`.
The fraction tends to zero as H grows.

To see why, track a pair of affine families x+3ᵃj and y+3ᵇj, starting
after the first shortcut step with a = 0 and b = 1. Splitting j into
even and odd parts flips both parity bits. If the parities differ, the
gap d = b−a goes up on one branch and down on the other. The quadratic
d(2H−d) then drops by one on average for 0 < d < H.

When the parities agree, the gap stays fixed. Count the low binary digits
shared by x and y, capped at the number shared by 1 and 3ᵈ, up to 2H
digits. Both branches lose a shared digit unless the cap hides some
agreement. Even at the cap, at least one branch loses a digit because the
two slopes differ at the next bit. The proof in `tick` makes this precise.
Weighting the quadratic by 4H+1 and the digit count by 2 pays for any
increase of the digit count when the gap changes. At gap H the quadratic
term alone covers the full time budget. Induction on time gives the bound.

Equal counts give equal slopes in the affine formula. The constant terms
can still differ. The kernel checks in `offset_example` that 48 and 49
balance by step six, when their values are 8 and 7, and 49 has met neither
neighbor by that time. Even a meeting bound of order 2/H at these block
sizes would decay too slowly to give the required power saving.

## Synchronizing translated blocks

`Translate.lean` handles the offset left at a return to equal slopes by
choosing additional binary digits of the input. For any r, d > 0 and
block length n+1, `block` produces u, l, t, z and c > 0 such that

    run (r + d(u + 2ˡj) + i) t = z + cj     for all j ≥ 0 and 0 ≤ i ≤ n.

The theorem also allows r = 0. For every j, the entire block reaches
the same number at the same time. Neither t nor the spacing depends on j.

* For equal slopes, the two states have a fixed gap D. Choosing the
  parameter modulo 8 lets the smaller state take any residue modulo 8.
  When D is even and positive, make both states even to halve it. For
  odd D > 1, use residues 1 and 2 modulo 4 in the appropriate order.
  Two steps use one odd input on each side and give gap (3D ± 1)/4.
  At D = 1, residues 4 and 5 modulo 8 merge in three steps.
* For unequal slopes, the drift inequality in `Return.lean` gives at least
  one choice of the next bit that decreases the potential. Choosing its
  upper barrier strictly above the initial potential forces equal slopes
  in finite time. This gives `merge`.
* Each merge persists on a finer progression. Refine repeatedly to add
  one point at a time to the block. The odd part of d is invertible
  modulo powers of two, so the construction works in any progression.

Combining this with `progression_count`, the theorem `block_count` gives
at least s³ distinct block starts up to Cs⁴ in the prescribed progression
for which the entire block hits a chosen target coprime to 3 at a common
time. That time may depend on the block. C may depend on its length,
the progression and the target. Counts refer to starts and allow overlaps.

In particular, arbitrarily long blocks reach 1 unconditionally. If Collatz
fails, `bad_blocks` gives the same lower count for blocks in which every
member fails. By `bounded_gaps_iff`, it would suffice to find one fixed
length and one progression of positive starting positions for which
every such block has at least one member reaching 1.

The synchronization proof selects a subprogression. It gives no bound
on the remaining proportion strong enough for the neighbor test, and it
cannot prescribe all the bits of a particular starting value.

## Descent from the first bad pair

Write the pair as X−2, X−1. If Collatz fails, a first pair of consecutive
counterexamples exists. In fact, for any odd counterexample n, both 4n
and 4n+1 reach the same value as the first step of n after three steps.
Even counterexamples can be halved until odd. Thus every counterexample
m satisfies X ≤ 4m+2 for the first pair. This also applies to every
iterate of either member.

### Earlier pairs through meetings

`Gaps.lean` tests whether a pair starting at some positive y < X−2
can be proved bad by meetings alone. For each of y and y+1, allow a
separate meeting with either member of the original pair at respective
times s and t. The rule is t ≤ K and s ≤ t + budget.

For X ≥ 64 divisible by 2ᴷ, K ≥ 1, the following statements hold.

* At budget zero any meeting from below X−2 must start at X/3−1,
  X/2−1 or 3X/4−1, using only integral values. The proof compares
  the two rising paths with the maximum possible value after s steps.
* At budget two, an earlier pair exists exactly when 3 divides X.
  In that case the pair starting at 2X/3−2 works already at budget one.
  For the exclusion, two consecutive inverse doublings would exceed
  the available growth. This forces the final steps to agree, reducing
  the proof to a few initial steps.
* Budget three also works when K ≥ 3 and X is 1 modulo 9. These
  results do not settle larger budgets or meetings past step K.

### A quarter of the starting value

`FirstPair.lean` proves that a first bad pair requires X ≥ 65538,
X nonzero modulo 6 and X different from 64 modulo 72. If X = 4n+2,
then n must be the least positive counterexample and must be odd and
divisible by 3, giving X = 14 modulo 24 in this case.

By `quarter_iff`, it suffices to show that for every X passing these
tests, at least one of the two trajectories eventually falls strictly
below (X−2)/4. There is no uniform time limit for this test. For any
T take q = 4ᵀr with r arbitrarily large and r = 2 modulo 3. The pair
with X = 8q−2 passes the residue tests, lands together at 3q−1 after
three steps and then has at least T consecutive odd steps. The left
member touches the threshold at step two. This explains why the strict
inequality matters. An argument for unbounded observation times is
still missing.

## After a long rise

Write n = 2ᵃm−1 with a positive and m odd. After a odd shortcut steps
the trajectory reaches 3ᵃm−1. The next step is a halving.

### A necessary condition on the least counterexample

`Exit.Least.single` proves that a least counterexample must have exactly
one halving before the next odd step. Set z = 3^(a−1)m. The smaller
start (n−1)/2 reaches z−1 after a−1 steps. If 3z−1 is divisible by 4,
then z is 3 modulo 4. In two further steps both 3z−1 and z−1 reach
(3z−1)/4. Minimality would then imply convergence of n.

The remaining case is z = 1 modulo 4. Some of these starts also admit
a shortcut. For instance, for z = 185 modulo 256 the two paths agree
after eight further steps. See `Exit.Least.exit`.

### Consecutive rise lengths with a common outcome

Fix a block length n+1. The theorem `Ladders.consecutive` gives a
single D such that for every odd m and every starting exponent B,
some a between B and B+3D satisfies

    run (2^(a+i)m − 1) (a+i+D) = run (2ᵃm − 1) (a+D)    for 0 ≤ i ≤ n.

Thus the starts all have the same outcome. This does not identify that
outcome. The proof first synchronizes finitely many affine families
with slopes that are powers of 3 by choosing more bits of a common
parameter. It then uses powers of 9 to steer 3ᵃm to the required residue
while preserving its low three bits.

### Why bounded waiting cannot connect the whole sequence

Fix any m equal to 5 or 7 modulo 8, including m = 5. For any time
budget T and any B > 4T, `Cut.frequent` gives a cutoff a between B and
B + 2·2ᵀ such that

    run (3ⁱm − 1) s ≠ run (3ʲm − 1) t    for i < a ≤ j and s,t ≤ T.

The budget starts separately at the end of each rise. Even a chain of
such meetings at this fixed m cannot cross the cutoff.

The arithmetic reason is that one can choose 3ᵃm + 1 divisible by 2ᵀ.
For indices j ≥ a the value after adding 1 stays on or below the
corresponding linear trajectory starting at 3ʲ⁻ᵃ(3ᵃm + 1). For i < a
the first halving puts it strictly above the analogous trajectory, and
the inequality persists through step T. The proof bounds the rounding
error to show a meeting would require identical linear coefficients.
`Cut.across` handles even small m by treating the lowest indices separately.

Long synchronized blocks and these cutoffs can coexist. The waiting
time in the block theorem depends on the requested length. The cutoff
theorem leaves open meetings at later times and paths through other
cofactors.

## A logarithmic neighbor criterion

The positive-density work of Mazur and the
[Axiom Math formalization](https://github.com/AxiomMath/CollatzPositiveDensity/tree/c2e1f71e5ac8f54292d633cda70d23853c4e2c42)
suggests a weaker target for the neighbor test. Write N = 2ᵏ.
`LogGap.Test` asks for a constant C such that for every k ≥ 4, some
finite time T gives

    k² S(N,T) ≤ C N.

The theorem `LogGap.minority` shows that this would bound the less
frequent outcome in [N,2N) by a constant times N/k. The proof first
controls changes by binary refinement. In the two subdivision trees,
summing the normalized errors over all deeper levels then costs O(1/k),
using 1/j² ≤ 2/j − 2/(j+1). The alignment argument forces all cells
with sufficiently small error in both trees to have the same color.

`LogGap.log_iff` proves equivalence to Collatz **assuming** positive
lower density of odd starts reaching each fixed target coprime to 3.
Doubling each odd start into [N,2N) preserves distinctness and the
outcome. Thus two targets with different outcomes would contradict
the minority bound. The original unconditional neighbor criterion
remains available in `Boundaries.lean`.

The optional `scripts/DensityBridge.lean` checks the implication from
the statement of Axiom Math's
[endpoint theorem](https://github.com/AxiomMath/CollatzPositiveDensity/blob/c2e1f71e5ac8f54292d633cda70d23853c4e2c42/CollatzPosDens/Main/EndpointNotThreeDvd.lean)
to this input. It uses their definitions, discards the clock bounds
and handles the floor. The external proof uses Lean 4.35.0-rc2 and
Mathlib. It was not rebuilt here. The optional check under Lean 4.36
takes the theorem as a parameter. To reproduce it, set LEAN_PATH to
the output of `lake env printenv LEAN_PATH` from a Lean 4.36 project
with Mathlib and run `bash scripts/check-density.sh /path/to/CollatzPositiveDensity`
at the linked revision. The standard build still needs only Std.

## Short observation times and the square-root rate

The [November 2026 preprint by Petojević and Tamura](https://arxiv.org/abs/2611.39424)
discusses the square-root tail of balanced pair meetings. Balanced
meetings use equal times and equal odd counts. The local score allows
different times and either neighbor. The following lower bound for
this score is independent of the preprint.

`SquareRoot.square_score` proves that for k ≥ 3 and N ≥ 8(k+2)2ᵏ,

    N² ≤ 6912 k S(N,k+1)².

After four steps, the two outside starts 8 and 10 coincide with one
odd step each. The middle start 9 has taken three odd steps. The
outside pair remains together on the corresponding binary lifts.
When the middle count leads by d, exposing another bit either keeps
the lead fixed or gives d−1 and d+1 on opposite lifts.

With h bits left, assign the nonnegative weight

    max(0, R²d − d³ − 3hd)

to a positive lead and zero otherwise. The cubic identity for d−1
and d+1 shows that its average cannot decrease when h drops by one.
Taking R slightly larger than √(6k) gives initial weight at least R²
and weight at most R³ per residue. This forces a fraction of order
at least 1/√k to retain unequal slopes. The affine argument from
`Horizon.lean` handles possible meetings at unequal times.

At N = 2ⁱ, any witness to the logarithmic test with T = k+1 in the
range above must satisfy i³ ≤ 6912 C² (`SquareRoot.deadline`).
This says nothing about later meetings. The missing upper bound
requires controlling the actual trajectories beyond that range.

## Repeated endpoint pairs

`Compression.packet_iff` gives a second reduction under the same explicit
fixed-target density hypothesis as `LogGap.log_iff`. Put N = 2^k and
R = 2^⌊k/256⌋. If Collatz fails, then at arbitrarily large k there are
more than R³ distinct x in one aligned interval of length R⁶, all between
1 and N−1, such that

* all x have one common odd-step count after k steps, and all x+1 have
  another common count (possibly equal to the first)
* every pair (x,x+1) lands on the very same ordered pair (u,v) at step k
* exactly one of u and v reaches 1.

The proof also controls how much these trajectories shrink. Write
N (run(x,k)+1) = 3^odds(x,k) (x+1) + E(x,k). Over any N consecutive
starts, the sum of E is exactly k 4^k / 4. Bounding both E and the
multiplicative weight discards few starts. On those retained, E ≤ NR
and 3^odds R⁶ ≤ N. Within a single interval, knowing the odd count
and the endpoint modulo 3R then determines the exact endpoint.
Counting these possibilities bounds the number of changes of outcome
unless one pair repeats many times.

The remaining test only mentions finite orbits. For every sufficiently
large k, each such list satisfying the regularity and repetition conditions
(with no outcome condition) must have endpoints that meet, possibly at
different times. The proof gives no deadline for meeting. The optional
density bridge checks this reduction against the same external statement.

### A deadline that fails

`Delay.delayed` is unconditional. For every n ≥ 1 and k = 65536 n,
there is a list satisfying `Packet` whose endpoints do not meet in
the next n steps, even allowing unequal meeting times. The construction
starts with the gap in odd counts between 2^d−1 and 2^d. Averaged over
the two next bits, the positive part of the excess gap cannot decrease.
Enough starts retain a gap of at least 4n to force a repeated pair whose
endpoints are too far apart in size. This does not rule out a later meeting.

### Removing the large-gap examples

`Balanced.balanced_iff` narrows the meeting test further, still under
`LogGap.DensityInput`. It suffices to treat the lists above for which
the absolute difference d between the two odd counts satisfies d⁸ ≤ k⁶.

The unconditional estimate `Balanced.moment` at t = 0 bounds the sum
of d⁸ over the N starts by N (7k)⁴. To prove it, attach the value
(d² + 7t)⁴ to each start with t bits left to expose. Appending a bit
either preserves both gaps or moves the signed difference by opposite
unit steps. The average of the two new values cannot exceed the old
value. Consequently the starts discarded by the new condition number
at most 7⁴ N / k² for k positive, within the allowance of the density
argument. For n > 2^40 this condition excludes the gap of at least 4n
used at k = 65536 n in the delay construction.

The bound does not establish a meeting deadline for the remaining
pairs, or even that they eventually meet. This is the open step.

## Flipping the highest bit

`TopBit.lean` compares x and x+N for 0 ≤ x < N = 2^k. Their first
k parity bits match exactly. At step k their endpoints are u and
u+3^a, where u = run(x,k) and a = odds(x,k). Let F(k) count pairs
with different outcomes. For lists of distinct odd starts below N
reaching two fixed targets with different outcomes, of respective
lengths A and B, `TopBit.pressure` proves

    2 A B ≤ k N (3 F(k) + F(k+1)).

This bound is unconditional. The key is an exact independence identity.
Take a uniform integer below N² and fix its low bits x. The endpoint
after k steps ranges through u+3^a j for 0 ≤ j < N. Since the stride
is odd, the low k endpoint bits are uniform for every x. Comparing
the outcomes of the low bits before and after each step costs at most
the discrepancies from deleting high bits. Summing these costs along
the k steps gives the bound.

Under `LogGap.DensityInput`, a counterexample therefore forces
3 F(k) + F(k+1) ≥ N/(C k) for some C at **every sufficiently large k**.
`TopBit.top_iff` gives a finite meeting test. Write M(k,T) for the
number of the above endpoint pairs that fail to meet within T further
steps, allowing unequal clocks. For any C and lower cutoff K it suffices
to find one k ≥ K and T with C k (3 M(k,T) + M(k+1,T)) < 2^k.
The zero start is included and may always be missed.

### How many highest-bit pairs meet early?

The answer is exponentially few. For even k ≥ 1024, `TopDelay.few`
bounds the fraction that meet within T ≤ k/8 additional steps by
2^−⌊k/128⌋. This holds without a density hypothesis. Since one of k
and k+1 is even, `TopDelay.deadline` proves that every successful
highest-bit test at k ≥ 1024 with C positive needs T > k/8.

For k = 2n a fixed endpoint has at most 3^n possible inputs, since
each two-step inverse has at most three branches. Specify the odd
count a, the endpoint u modulo 3·2^T, and two meeting times. If
3^a ≤ 2^T, then u < 3·3^a already determines u from the residue.
Otherwise two distinct solutions in that residue would force identical
affine slopes. That would require equal times and equal odd counts,
which cannot erase a starting difference greater than 2^T. The resulting
upper bound on the number of early meetings is

    (k+1) 3·2^T (T+1)² 3^(k/2).

The proof gives no upper bound on the time needed for the test to pass.

### Counting distinct lower endpoints without external density

`Distinct.distinct` uses only this project's proofs. If Collatz fails,
there are constants C and K such that for every n ≥ K, the following
set has at least 2^⌊n/16⌋ / C elements. At levels k = 4n and 4n+1,
take the pairs (x,x+2^k) with x < 2^k and different outcomes. Keep only
the lower endpoint run(x,k), counting each value once across both levels.

For each row of the independence identity, choose the opposite outcome
in a window below 2^k using `Routes.two_basins`. This yields a lower
bound of order 2^(3k/4) / k on the weighted count of conflicting starts.
To control repetitions, the kernel checks all 81 target residues modulo
3⁴ for four inverse steps. There are at most seven inputs per target.
At k = 4n this costs at most 7^n, while the lower bound grows as 8^n / n.
The extra step at level 4n+1 costs at most a factor of two.

Thus `Distinct.distinct_iff` gives an unconditional test. At arbitrarily
large n, find a finite time T and a list of at most 2^⌊n/32⌋ exceptional
lower endpoints. Every highest-bit pair on both levels whose lower
endpoint is off the list must meet within T further steps. One list entry
can excuse many starts and several different powers of three. No proof
that such lists exist is known here.

## A proof plan using squared parity imbalance

`Energy.finish` states the end of the proposed proof before the estimates.
For a start x let d(x,t) be the number of odd steps minus the number of
even steps in the first t shortcut steps. For N = 2^k, sum over 1 ≤ x ≤ N.
At a dyadic time t write A for the sum of d(x,t)², B for the same sum
on the following t steps, and D for the sum of squared differences
between those two imbalances. The proposed control is

    B ≤ A + C N t
    A ≤ D + C N t

for a common constant C, arbitrarily large k and every dyadic t < N.
The exact identity E(2t) = 2A + 2B − D then gives E(N) ≤ (3C+1) N 3^k.
This part is proved as `Energy.propagation`.

`Energy.detection` proves that if Collatz fails, E(N) eventually exceeds
every constant multiple of N 3^k. A counterexample stays above 2, so the
fifth power of its value gains at most a factor 2^9 before the halving
on an odd step. For t ≥ 20k this forces d(x,t) ≥ t/18. The backward
tree supplies enough such starts to contradict the propagated bound.

`Energy.of_control` combines these proofs without an external density
assumption. The control estimates over the full time range are open.

`Energy.fresh_both` in `Fresh.lean`
gives A = B = Nt and D = 2Nt when 2t ≤ k. This uses exact parity
pairing and the uniform low-bit transport from the highest-bit argument.
`beyond` proves both estimates with C = 3 even when 2t > k, provided
(2t−k)² ≤ t. The unexposed suffix may be completely biased. Its effect
on the imbalance is at most its length. `of_outside` leaves only the
times beyond this range as a hypothesis.

## Removing the transport hypothesis

`Persistence.of_test` uses only one averaged estimate. On each orbit
cut the first N = 2^k steps into aligned windows of a given power-of-two
width 2t. If the halves have a and b odd steps, charge the window

    max(0, 40 min(a,b) − 21t)².

Only windows where **both** halves have an odd fraction above 21/40
can contribute. For arbitrarily large k it would suffice to bound the
total charge by C N² at each width, summing over all the windows for
each of the starts 1 through N. Pairing the windows accounts for both
halves at once. The proof uses the one-sided score max(0, 40a − 21t)².
Twice the parent score is at most three times the sum of the two child
scores plus three times the charge.

Run `python3 scripts/persistence.py` for a finite comparison. At k = 16
the maximum charge divided by N² is about 0.047502. On the 3x−1 map the
corresponding value exceeds 281519 even when discarding all starts that
visit its fixed point 1 during the observation. The script reuses shared
orbit segments and counts odd steps with exact integers. These finite
observations do not establish an asymptotic bound.

### Only three widths are necessary

`ThreeWindows.three_iff` further reduces the task. Use N = 2^(4n) and
choose t ≥ 48n. For each start from 1 to N, take only the first window
of each width 2t, 4t and 8t. Flag the start if the three charges sum to
at least t². It suffices to make the number of flags smaller than 8^n / C
for any positive C at arbitrarily large n, allowing t to depend on n.

The key is a stronger estimate along a bad orbit. For x ≤ 2^k, a
counterexample must have 5 odds(x,s) ≥ 3s − 3k at every time s, since
its odd inputs stay above 7 and (25/8)³ < 2⁵. When t ≥ 12k, the first
half of each tested window has excess at least t. If every second half
had excess below t, adding their odd counts to the first t steps would
contradict the estimate at 8t. Thus every counterexample is flagged.
The inverse-tree theorem supplies the required lower bound on flags
if there is even one counterexample.

## Extending the input with higher bits

`Tilt.of_transfer` is the proposed final proof with one outstanding
helper. There is no external density hypothesis. Use a block size
N = 16^n, a base window t = 2560m with m ≥ n ≥ 1 and h ≥ 10240m.
Let F(j) count flags among jN+1 through (j+1)N with the three widths
above. The verified estimate is

    average of F(j) over 0 ≤ j < 2^h ≤ 3.

More precisely, for each fixed x, at most a fraction 3/16^n of the
starts x+Nj are flagged. The proof weights an even step by 19 and
an odd step by 21. Over a complete block each fresh step multiplies
the mean weight by 20. The low 4n bits can be arbitrary. After them,
the odd stride in the affine iterate permutes the new bits. A first
half with at least 21 odd steps per 40 earns a factor of at least
20^m over the mean at length 2560m, enough to offset even the most
expensive fixed prefix. The union bound uses three first halves.

The open helper `Tilt.Transfer` asks for arbitrarily large n with
some such m,h for which

    F(0) ≤ average of F(j) + 4^n.

That would give F(0) ≤ 3+4^n, contradicting the lower bound 8^n/C
forced by any counterexample. The exact column estimate allows
exceptional choices of the higher bits, including all zeros.

`Tilt.exceptional` proves that a translation-independent version of the
helper is false. For every fixed n ≥ 2 and all sufficiently large m, one
can choose h and a block inside the average where **all 16^n starts
are flagged**. The earlier synchronization theorem makes the starts
share an endpoint. Its remaining progression has odd stride, so further
bits can impose a long run of odd steps. The bad block can depend on m.

`Tilt.transfer_iff` checks the converse as well. If Collatz holds, every
fixed block eventually has zero flags as m grows. Proving the comparison
for the initial block is equivalent to the original conjecture. The
averaging calculation by itself does not give that comparison.

## A bounded inverse-tree root

`Forest.bounded_root` gives any target x coprime to 3 an aperiodic
ancestor y coprime to 3 with 3y < 64x. Of two odd predecessors reaching
the same x by a single odd step and then halvings, at most one can be
periodic. Otherwise a common multiple of their periods would put the
shorter predecessor at an even interior point of the longer path.
The branching table supplies two exponents at most six. Combining this
with `Forest.cube_at` makes the size constant in the inverse-tree count
explicit even if a target lies on a cycle.

## A fixed-clock distribution certificate

`Collatz/Certificate.lean` indexes odd starts by 2i+1. The clock begins
after their first step, at 3i+2 for the plus sign and 3i+1 for the minus
sign. At level k, among 0 ≤ i < 2^k, allow at most 2^⌊k/2⌋ targets that
have not hit 1 in 32(k+1) further shortcut steps. The clock and budget
are choices for this attempt. A certificate carries two successive levels.

For the plus sign, index 4i+2 has target 4(3i+2). For the minus sign,
index 4i+1 has target 4(3i+1). These targets copy the old count after
two halvings. To extend a certificate it suffices to bound the number
of unresolved targets in the other three residue classes at level k+2
by the level-k budget. This is the open estimate `Distribution.Estimate`.
`Distribution.mirror_rejects` proves that the minus sign fails it at k=1.

The quantitative consequence is `Distribution.logarithmic`. If the
estimate holds, every positive x ≤ 2^d reaches 1 in at most 97d+4449
shortcut steps. Eventual convergence alone gives no such time estimate.
In fact `amplify` needs only one count at level 3d+138 with any positive
deadline T to give the bound T+d+1. The proof uses the bounded inverse
root above. Ancestors of a target above 2 cannot visit 1 before the
target, and each unresolved index can account for at most two of the
ancestors coprime to 3.

After the standard build, run `lake env lean scripts/CheckCertificate.lean`
for the optional finite kernel check of the first eleven extensions.

### The mirror failure persists at all large scales

`Mirror.Tail.eventually_fails` proves that at every level k ≥ 312, the
minus map exceeds the allowance in the three new residue classes for
**every deadline**. Raising the base case or waiting longer cannot repair
this failure.

The proof grows two odd predecessor branches from 13, which enters
the cycle of 5 after six steps. It uses weights modulo 27 and splits
modulo 81. The kernel checks the integer inequalities for each residue.
For an odd target y ≥ 5 and predecessor x with 3x = 2^a y + 1, the
bound 15x ≤ (5·2^a + 1)y pays for the plus one in this inverse formula.
The allocation proves there are at least 2^(4m) distinct odd ancestors
of 13, coprime to 3, below or equal to 2^(7m+32). Each supplies a
distinct index in the three new classes, since either x or 2x is 1
modulo 3 and neither is divisible by 4. The exponent 4/7 beats the
certificate's 1/2.

### A limit on reusing short orbit segments

`Collatz.Fence.excess` proves that for T ≥ 2 and k ≥ 6T+4, with N = 2^k,
there is an arithmetic progression of **budget k + 1** fresh indices
in [3N,4N), with stride 6^T. For every such index i, the first T steps
from 3i+2, including time zero, avoid the first T steps from **every**
y ≤ 6N. The two times can be different. This includes y = 1 and every
target at level k+1.

The indices satisfy 2^T ∣ i+1 and 3^T ∣ i. The binary condition forces
the new target x = 3i+2 to rise for T steps. If an old orbit meets it
at a later time, the ternary condition lets us subtract a multiple of
a binary period from the old input. Bounding the growth of the residual
orbit gives 3y > 2(x−2), impossible in this range.

In particular, even a 64-step search on both sides misses more than
the allowance at every k ≥ 388. This rules out covering the fresh
indices by such meetings plus the allowance alone. The bound leaves
longer searches open. It gives no violation of the proposed deadline.

## Matching the square-root lower bound

`Collatz.Coupling.sharp` proves that for k ≥ 3 and N ≥ 8(k+2)2^k,

    N² ≤ 6912 k S(N,k+1)²     and     k S(N,k+1)² ≤ C N².

Here S is the neighbour score defined above, allowing unequal clocks
and either neighbour. The upper bound only needs the left neighbour,
at equal times with equal odd counts. The constant C is absolute and
far too large for numerical estimates. The lower bound comes from
`SquareRoot.square_score`.

The proof considers affine pairs x + 3^a j, y + 3^b j with a ≤ b.
Each bit of j produces two children. Reorder if necessary and let
d = b−a. Track an integer w with |y/3^d − x| ≤ w². Depending on the
parity of the first input, the next w can be taken to be the floor
of 0.71w or 1.23w, plus two. Reordering at zero gap can only improve
this bound. The average multiplier is 0.97.

* `Coupling.lean` weights w by 0.98^d. A concave term proportional to
  1−0.99^d pays for rounding when d moves. If the parities agree,
  the shared low-bit count from `Return.tick` supplies the decrease.
  Everything is scaled to integers.
* `LagCost.lean` bounds the shared-bit cap at positive gap d by twice
  the increment of T(d) = d + floor(d/2) + floor(d/4) + … .
  Since T(d) ≤ 2d, the total cap cost through H is linear. A second
  concave function uses this to pay for delays at each gap, with
  initial cost O(H) at gap one and a barrier H² at gap H.
* `Meeting.lean` handles small w at d = 0 separately. A uniformly
  bounded number of extra bits suffices to force a meeting on at
  least one branch. Charging the other branches proves a bound of
  order 1/H on the fraction missing at time H².
* `MeetingRate.lean` sums complete blocks and bounds the remainder.

This proves a meeting rate in the range where the input supplies fresh
binary digits. The neighbour criterion needs substantially fewer misses
and allows longer clocks. The square-root lower bound prevents bridging
that gap by improving just the constant.

The sharp rate is a tidy result, but it is not progress toward Collatz.
The argument does not depend on the sign of the map, and the README
already notes that constants alone cannot close the gap.

## Attempts targeting the sign of the correction

The shortcut maps are T±(2n) = n and T±(2n+1) = 3n+2 or 3n+1.
Negation exchanges their actions on opposite halves of the integers.
We want a consequence of a component avoiding 1 that is impossible
on the positive side. A component means all positive starts sharing
an eventual orbit, allowing different times.

### Tests before accepting a new reduction

* Exhibit the object on the minus side. Prove that the proposed open
  bound fails there and identify the step sensitive to the sign.
* Explain what excludes the component of 1.
* Cover both cycling and escaping trajectories, or label a partial result.
* Reject a disguised restatement of reachability. Record a failed method
  with its obstruction so we can cross it off without losing the evidence.

### 1. Invariant colourings and signed boundaries

Colour one component avoiding 1 by 1, the rest by 0. Write g(n) =
f(n+1) − f(n). Compare signed sums over binary and ternary blocks,
retaining their orientation. Test the basins of 5 and 17 separately
and together on the minus side. Look for directional inequalities
that survive summation with bounded endpoint terms. Earlier work in
Collatz/Boundaries.lean uses unsigned changes.

### 2. Accumulated inverse corrections

For odd predecessors 3x = 2^a y ∓ 1, sum the signed correction over
branches of an inverse tree. Try cancelling the multiplicative part
while controlling the remaining boundary terms. Test candidate
inequalities on the tree of 1, including its nonperiodic branches.

### 3. Recurrence without a periodic orbit

A word of length k with a odd steps has 2^k T^k(x) = 3^a x ± C
with C positive if a > 0. A return detects the sign through 2^k − 3^a.
Try to retain this information for collections of near returns. Check
the error against C before using a recurrence principle. A cycle-only
argument leaves escape open.

The three results below close the three directions above, in order.

#### Result 1a. ~~Eliminate reflected boundaries with a fixed enlargement~~

For offset b = 1 (minus) or 2 (plus), the exact signed identities are

    g(n) = g(2n) + g(2n+1)
    g(3n+b) + g(3n+b+1) + g(3n+b+2) = g(2n+1) + g(2n+2).

Both telescope. Run `python3 scripts/colourings.py` to see three mirror
examples. Their first 65,536 differences have respectively 17,300,
18,483 and 17,559 changes, with signed sums 0, 1 and 1.

**Lean theorem** `Collatz.Reflection.reflect`. Given any window width B
and positive integer K, all sufficiently large multiples M of a suitable
D admit the following construction for every invariant mirror colouring f.
There is a binary colouring h with h(1) = 0, h(x) = h(T₊ x) for every
x ≤ KM, and h(M−y) = f(y) simultaneously for 1 ≤ y ≤ B. In particular
one can force h(M−5) = 1 and h(M−4) = 0. No fixed linear enlargement
of the range of equations can exclude even this particular boundary.

Start a plus orbit x and a minus orbit y with x+y = M. Their sum z
changes by factors 1/2 or 3/2 while even. After a odd steps,

    a z + 6KM y ≤ 6KB z

holds until and including the first exit of x above KM. Each odd step
uses the minus correction to gain one unit of a. This bounds a and y,
and hence the total time, since even steps strictly decrease y. Taking
M sufficiently divisible keeps z divisible by 6KB+1 until exit. Thus
the exit vertex alone recovers y by its negative residue. Colour each
start by its exit label, using zero if it never exits. This argument
requires no periodicity on either side.

The colouring can violate equations above KM. Nothing here constructs
a Collatz counterexample or forces the boundary to be the first one.
Global sums and arguments exploiting minimality remain open.

#### Result 2a. ~~Make the normalized endpoint vanish by equal splitting~~

Follow two distinct odd predecessors per vertex, with equal probability.
Write P for the product of factors 3/2^a along the path from the root,
initially 1. Across 2^a y = 3x+1 the normalized value Py loses P/2^a.
The mirror gains that amount. This sign change is real, but the
accumulated plus loss is too small for this argument.

**Lean theorem** `Collatz.Correction.survives`. At every depth at least
5/12 of the initial value survives on average. For a finite tree clear
all powers of two with one common denominator. The Lean statement uses
layer totals, distinct odd labels, and a cap by the scaled root M.
`edge` checks the single-edge accounting. To apply it to a full binary
tree, each parent occurs twice as input, outgoing values never increase,
and labels at equal depth are distinct since each odd input determines
its next odd value uniquely. No assumption of distinctness across
different depths is needed.

Indeed, at depth n the loss for input 2i+1 is at most M/(6i+4).
Of 2^n distinct indices, at most 2^(n−1) are below 2^(n−1). Peeling
the larger half recursively bounds the sum by (3+2n)M/12. The mean
loss summed over n ≥ 1 is at most 7M/12. This covers the component
of 1 as well. Concentrating weight on rare branches is a separate
question. For escaping paths see also `Growth.lean` and its uniform
correction bound.

#### Result 3a. ~~Use relative closeness and a fixed modulus to detect the sign~~

**Lean theorem** `Collatz.NearReturn.any_pattern`. Fix any B ≥ 2, modulus
q ≥ 1, factor F, lower cutoff N, and target m coprime to 3. Specify any
finite sequence of up and down directions. A single orbit leading to m
contains segments x → y of the specified directions in that order, with

* x,y > N and x ≡ y modulo q,
* max(x,y) ≤ (1+1/B) min(x,y),
* 2^t y = 3^a x + c with c > 0 and |x−y| > F c.

Upward segments have 3^a > 2^t, the slope sign of a mirror cycle.
Downward segments necessarily have 3^a < 2^t. Putting m = 1 gives
all these patterns on convergent trajectories. A hypothetical bad
component would also admit them by taking a target after an odd step.
The construction allows arbitrary connecting stretches. It gives
neither infinite recurrence on one orbit nor a bound on total time.

To construct a segment, approximate 1 by 3^j/2^e from the chosen side.
Prescribe j odd steps per e-step block for q+1 blocks. Two block
endpoints agree modulo q. The initial precision ensures that even
the product over all intervening blocks is close to 1. Translating
the segment start by 2^t q times an integer preserves its parity word,
its congruence and its offset c. The miss grows without bound. Steer
the translated endpoint to the target using the progression theorem.
Taking modulus 3q keeps the new start coprime to 3, so we can prepend
another segment and build the pattern backwards.

The exact return identity reads (2^t−3^a)x = c − 2^t(y−x). Relative
closeness, congruence and repeated approximate returns together still
allow the last term to dominate. Any attempt to recover the cycle
argument this way needs additional control of the signed errors.
