# How much of a cycle must depart from a simple schedule?

15 December 2026. **Paper proofs with ineffective onsets.** Let T halve
even numbers and send odd numbers to (3x+1)/2. Logs are binary and
λ = log 3, β = λ−1.

* In a hypothetical primitive positive integer cycle with p odd
  departures and S shortcut steps, retain any fixed number of
  disjoint arcs of consecutive odd departures. On each retained
  arc allow its own mechanical schedule at slope S/p. The number t
  of freely rewritten odd departures satisfies

      t/p ≥ λ/(2λ−1) − o(1) = 0.73042271… − o(1).

  This sharpens the one-cut fraction 0.575327… of
  [paper 237, C431](https://rstation.ai/problems/collatz/papers/237)
  asymptotically and keeps the same new constant for any fixed
  number of cuts. The explicit finite and rational bounds of that
  paper serve different purposes. The proof here also works for
  arcs of linear factor complexity with the right total clock.
  Without a clock restriction the latter still force t/p ≥
  1/λ − o(1) = 0.63092975… − o(1).
* For a positive integer start x with N consecutive distinct input
  states, let P(h) count distinct contiguous length-h factors in
  the N parity bits, read before each step. For even h tending to
  infinity with N/h and (log x)/h bounded and N ≥ h,

      N ≤ log x + 11 (P(h)+h)²/h + o(h).                         (1)

  For example, on any escape starting from fixed x, to see more
  than Ah factors it suffices to take ceil(Kh) bits for any fixed
  K > 11(A+1)² and all sufficiently large even h. This makes the
  horizon dependence in [PR 162](https://github.com/AnarchoSystems/Collatz/pull/162)
  quantitative while leaving the onset ineffective. It gives no
  comparable uniform assertion for K growing with h.

The main points are a covering by pieces that may start at arbitrary
offsets and a bound on how much new height the free parts can buy.

## Arithmetic input

I use the paper inequality (1) from
[PR 163, fixed text, §1](https://github.com/GigaChadMK/Collatz/blob/d5043d46ac83ed6c48073273620314d63e8b811d/Collatz/updates/translates-and-defects.md).
This is a dependency on a mathematical argument, with no mechanical
certification. In the form needed here, fix B,C,η > 0 and J.
From x ≤ 2^(Bn) take L ≤ Cn steps with every state through the
endpoint ≥ 2^(ηn). Partition the bits into ≤ J pieces. For each
distinct piece w define c by

    2^|w| z = 3^a y + c(w),

where a counts ones and y,z are the two endpoints. Then

    L ≤ log x + ∑_{distinct w} log max(1,c(w)) + o(n).           (2)

Indeed keeping all factors of the nonzero corrections and charging
equal corrections of different words separately only enlarges the
bound. Always c(w) ≤ 3^|w| − 2^|w| by induction. A second bound
useful on a free piece of length V with a ones is

    log max(1,c(w)) ≤ V + βa + log(V+1).                         (3)

An odd step at offset j contributes 2^j times three to the power
of the number of later odd steps. There are at most V terms,
and each later odd step replaces at most one factor 2 by 3
relative to the bound 2^V.

## A finite covering lemma

Let a binary word have length N and P distinct factors of length
h=2m. Given 0 < ε < 1 it can be partitioned into boundedly many
pieces with sum of **distinct** piece lengths at most

    3P + 3m + 2εN.                                               (4)

The number of pieces depends only on N/m (an upper bound suffices)
and ε. Lengths below h are allowed, in which case P=0.

Take grid cells of length m starting at 0,m,2m,... . Pay literally
for the initial cell and the tail where fewer than 2m bits remain
at a cell start, at total cost ≤ 3m. For an interior cell starting
at i take the m length-2m words starting at i−m+1 through i.
Each contains this whole cell.

Keep a collection of representative regions with their candidate
words. If any candidate has occurred among those stored, represent
the cell by the corresponding substring of that stored occurrence.
Otherwise store the whole union region for these candidates. Let r
be their number of distinct words. The sum of r over new regions
is ≤ P. We show each region can be stored in pieces of total
distinct length ≤ 3r+2εm.

Number the candidate starts locally from 0 to m−1. If r=m, store
the region literally at cost 3m−1. Otherwise among starts 0,...,r
there are equal words at u<v. The span [u,v+2m) has period v−u.
Among starts m−1−r,...,m−1 choose another equal pair at p<q.
Then [p,q+2m) has period q−p. Store [0,u) and [q+2m,3m−1)
literally. The middle splits at m into two periodic strings, of
periods v−u and q−p respectively.

A periodic string of period d costs at most d+εm. Choose a tile
length equal to d if d≥εm and otherwise the largest multiple
of d at most εm. Store a tile once, splitting it also at the
length of the final partial copy. If the string is shorter than
a tile store it literally. This uses boundedly many pieces since
the tile length is at least εm/2. For the two periodic parts the
fringes plus periods cost

    u + (v−u) + (q−p) + (m−1−q) ≤ 2r.

Finally every cell, including one that introduced a region, is a
concatenation of substrings of the stored pieces. Refine each
stored piece once at all requested substring endpoints and use
this common refinement for every copy. This costs at most its
original length in distinct pieces. All counts are bounded for
fixed N/m and ε. This proves (4).

## Paying for low states

For (1) call an input low if it is below 2^h. There are at most
P(h)+h such inputs. Except for the last h−1 dates, the corresponding
words distinguish the low inputs since identical parity words
imply congruence modulo 2^h by the affine identity.

Form maximal runs of inputs ≥ 2^(h/4) and keep only runs reaching
2^h. All discarded dates are low. Each kept run except possibly
the initial one starts below 2^(h/4+1) and uses at least h low
dates before first reaching 2^h, for large h. Indeed a step on
this run increases the logarithm by at most β+O(2^(−h/4)) and
β<3/4. Thus there are at most 1+(P(h)+h)/h kept runs.

Apply (4) and (2) to each kept run at scale n=h. All states are
≤ 2^(O(h)) by the starting bound and the step bound, and the
last output is ≥ 2^(h/4−1). The number of runs is bounded for
fixed N/h. With ε fixed the length of a run starting at y is
at most

    log y + λ(3P(h)+3h/2 + 2ε · run length) + o(h).

Pay log x once if necessary. Since 3λ<5 and 1/4 + 3λ/2 < 5,
the remaining charge per run is ≤ 5(P(h)+h) apart from the
ε term and o(h). Add the discarded dates. With Q=P(h)+h this
gives N ≤ log x + Q + 5Q(1+Q/h) + 2λεN + o(h). As Q≥h,
the two Q terms and the quadratic term cost ≤ 11Q²/h.
Let ε decrease to zero after taking the normalized limsup.
This proves (1).

## Several arcs in a cycle

Each odd departure with exponent a (the valuation of 3y+1)
contributes one 1 followed by a−1 zeros. Write M for the minimum
state. Distinct odd inputs and closure give

    0 < S−λp = ∑ log(1+1/(3y)) = O(log(p+1)),    log M = o(p).

For the last assertion S−λp ≤ p/(3M ln 2), whereas the nonzero
linear form S ln 2 − p ln 3 is at least p^(−O(1)) in absolute
value by the standard linear forms in logarithms bound, as in
[paper 237, integer specialization](https://rstation.ai/problems/collatz/papers/237).
In particular all log heights are O(p).

More generally assume each retained arc has at most C h distinct
length-h binary factors at every h≥1 for a common fixed C. Write
g,V for its odd and shortcut lengths respectively. For mechanical
arcs the exponents are consecutive differences of floor(js+θ),
s=S/p. This gives V=gs+O(1). The ones occur at
floor(js+θ)−floor(θ) relative to the arc start. The indicator
at bit i is the difference of ceilings counting integers in

    [(i−{θ})/s, (i+1−{θ})/s).

Thus length-h factors come from a rotation of slope 1/s with
at most h+1 boundary points (all ceilings use the same one-sided
convention), so the linear bound holds.

Write R for the total retained shortcut length. We show

    R ≤ βt + o(p).                                               (5)

Fix a small δ>0, take even h with h/p tending to δ and cut the
cycle at its minimum, splitting a retained arc if necessary.
The linear complexity bound is inherited by substrings. Call
an input low if it is below 2^h. Inside each retained arc there
are ≤ (C+1)h low dates, by the congruence argument in the proof
of (1). We use no such bound on the freely rewritten part.

Consider maximal runs of inputs ≥ 2^(h/4) that contain at least
one retained date at height ≥ 2^h. The minimum is below the
threshold for large p. Each run starts with log height ≤ h/4+1
and the final output has log height ≥ h/4−1. The number of these
runs is bounded **independently of δ**. Indeed assign each run
to the arc containing its first qualifying retained date. At most
one assigned run per arc can start before that arc. Each other
assigned run uses at least h low dates within the arc before
reaching 2^h, as in the proof of (1). At most O(h) retained bits
overall are outside these runs.

Split each run at arc boundaries and apply (2) to the entire run
at scale p. The number of pieces before further partitioning is
bounded independently of δ. For each retained portion apply (4)
at length h. Its factors are still among those of the original
arc. Thus all retained charges combined cost O(h)+O(εp), with
constants independent of δ,ε. For fixed δ,ε the number of pieces
is bounded as p grows, as required in (2). Apply (3) on each
whole intervening or boundary free piece. Its shortcut length
cancels against its length charge in (3). Only β per free odd
step and O(log p) per free piece remain.

Summing gives R ≤ βt + O(h) + O(εp) + o(p), including the omitted
retained bits and the run entry heights. Take the normalized limsup
and then let δ,ε decrease to zero. This proves (5). Since R ≥ p−t,
it always gives t/p ≥ 1/λ − o(1). When R = λ(p−t)+o(p), as for
the mechanical arcs, the stronger fraction follows immediately.
This also allows distinct slopes tending to λ on the different
mechanical arcs.

## Scope and checks

For escape, (1) also implies that a linear-complexity stretch
of length N with distinct states must start at x ≥ 2^(N−o(N))
when N grows. Take h/N tending to arbitrarily small positive
constants in (1), restricting to log x ≤ N since larger starts
already suffice. An escape need not contain such stretches.

For a fixed odd translation b in place of +1 the affine correction
is scaled by b, adding at most O_b(1) per piece in (2) with absolute
values, as in the controls of PR 163. On distinct positive inputs
the absolute log corrections sum to O_b(log(p+1)) over p odd
departures. The linear form can have the other sign, so one uses
its absolute value. At large heights the same growth bounds apply.
The controls include the mirror and +5. Their small cycles do not
test the asymptotic onset. Neither conclusion distinguishes the
ordinary map or excludes arbitrary cycles.

Finite checks of the covering used every binary word of lengths
2 through 14 at every even h up to its length, plus 1600 perturbed
periodic words of length 20m for m=8,13,25,48. Across 209132
word/scale cases the checks compared borrowed substrings, tested
the two claimed periods and bounded the storage cost (whole tiles
of length max(d, floor(m/(4d))d) before endpoint refinement). The
mechanical factor bound passed 11505 tests for p=2 through 120,
S nearest to λp, phase zero, all h from 1 to S and all cyclic
starts. These checks do not certify the asymptotic arguments.
