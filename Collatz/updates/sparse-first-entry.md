# First entry to a sparse set and clocks along a moving orbit

**Paper proof.** A fixed-target clock estimate cannot simply be
applied with a target depending on the source scale. Here is a
uniform version along an entire hypothetical escaping orbit.
There is no upper bound on the target index, and the incoming
clock can even be shorter than the reference clock. The estimates
sum the errors over entry sites.

The argument uses the centered trit estimate of
[PR 218 §§3,7](https://github.com/AnarchoSystems/Collatz/pull/218)
from [Tao §7.1](https://arxiv.org/pdf/1909.03562#page=35)
and builds on the fixed-target argument of
[PR 219](https://github.com/AnarchoSystems/Collatz/pull/219).
For related questions see [Weaver on minimum cells and phase](https://rstation.ai/problems/collatz/papers/175)
and [synchronized returns through one anchor](https://rstation.ai/problems/collatz/papers/265).
Here the two clocks are indexed relative to the target, and we
need uniform control even far from the Gaussian window.

## 1. Moving target statement

Logs are binary. Use T for the shortcut, U for its odd-to-odd
map, λ=log 3 and μ=2−λ. Let x be odd with nonrepeating odd
orbit y_j=U^j x. Write l_j for its shortcut time to y_j.

For odd W in [X,2X) visiting y_j, let d be its odd-step count
to y_j **minus j**. Write C_j(d) for the number of such starts
divided by X and H_j(d) for their reciprocal sum. Set L=log X,

    g_L(d) = exp(−(L−μd)²/(4d)) / sqrt(4πd)   for d>0,
    g_L(d) = 0                                 for d≤0.

There are finite atomless positive measures B_i on a common
compact interval, of summable masses, with the following formulas.
Use P_j=sum_{i≤j} B_i and write |P_j| for its mass. Then

    H_j(d) = g_L(d) |P_j| + error,
    C_j(d) = g_L(d) ∫ 2^{frac(t−L−λd)} dP_j(t) + error.              (1)

For each formula, as X tends to infinity,

    sum_{d in Z} sup_j |error| + sqrt(L) sup_{d,j} |error| → 0.      (2)

The formulas include j=∞ meaning that the two orbits meet
somewhere, with d evaluated at any common point. In particular
the density of arrivals at y_j, counted relative to all integers
but using odd starts only, is |P_j|/(μ ln 2), uniformly in j.
The difference P_j−P_{j−1} describes first entry at site j.

The limit is along one fixed orbit. No uniformity over choices
of x, and no assertion that a nonrepeating positive orbit exists,
is intended.

## 2. A more general first-entry law

Let A be any fixed set of positive odd integers with

    #(A ∩ [1,R]) ≪ R^θ,             0≤θ<1.                        (3)

For each a in A choose integers b_a,c_a such that
log a + λ b_a − c_a stays bounded. These shifts can be arbitrarily
large. Label an odd start W by the **first** a in A that it hits,
including time zero, omitting starts that never enter. From the
odd and shortcut times n,s of this hit form

    d=n+b_a,        v=s+c_a,        t=log W − v + λd.

All marks t belong to one compact interval I. Indeed

    2^t = a 3^b_a 2^(−c_a) product_{odd departures u} 3u/(3u+1).

The product is bounded away from zero by distinctness through
first entry and [logarithmic digits](logarithmic-digits.md).

The same formulas (1) hold for the counts for a single label a
using its measure B_a. In place of (2) we have the stronger

    sum_a (sum_d |error_a(d)| + sqrt(L) sup_d |error_a(d)|) → 0.    (4)

To recover §1 take A={y_i}, b_{y_i}=−i and c_{y_i}=−l_i.
The distinct-segment result gives (3) and the product formula
along x gives bounded shifts in the required combination.
A visitor to y_j first enters at some y_i with i≤j, and every
such entrant visits y_j. The time differences d,v are unchanged
on continuing together. Summing (4) proves (2). The same result
applies to any selection of entry sites, even a selection varying
with X and d.

## 3. Summable errors on the two-sided clock lattice

Let F_a(d,v) be the measure of marks with mass 1/W per start
over **all** sizes at the specified label and clocks. Write
K_k(u) for the law of a sum of k independent positive geometric
variables of probabilities 2^(−e), e≥1, with K₀ unit mass at
zero. Put

    E_a(d,v) = F_a(d,v) − sum_{e≥1} 2^(−e) F_a(d−1,v−e).

Use the bounded Lipschitz norm on I (test and Lipschitz constant
bounded by one). We claim

    sum_{a,d,v} ‖E_a(d,v)‖ < ∞,
    sum_{a,d,v: v−λd≥R} ‖E_a(d,v)‖ ≪_D (1+R)^(−D)  for R≥0.         (5)

The decay is in log source size, not elapsed time. This difference
allows arbitrary delays at small states.

Each a contributes its zero-time source of mass 1/a. For every
labelled W with clocks d,v, the candidate V=(2^e W−1)/3 if
integral has label a and clocks d+1,v+e unless V belongs to A.
Such omissions cost at most sum_{V in A} 1/V, since the outgoing
exponent is unique. Both boundary sums converge by (3), with
exponentially small tails in the log size. An omitted term at
large v+e−λ(d+1) has large log V by the formula for V and
compactness of I.

As in PR 219 §2, replace 1/V by 3·2^(−e)/W and the new mark by
the old one at cost O(2^(−e)/W²). Indeed the mark changes by
log(1−1/(2^e W)). Extend tests constantly beyond I for omitted
terms. The signed remainder to sum is, against independently
chosen tests at each output cell,

    (2^(−e)/W) (3·1_{2^e W ≡ 1 mod 3}−1) f_{a,d+1,v+e}(t).

Fix e. On a shell Y=2^m≤W<2Y take h=floor(εm) with ε small.
Only O(2^h (Y 2^h)^θ) inputs can meet A through h shortcut
steps, by (3), T(z)≤2z and at most two inverse choices.
Choose ε so θ+ε(1+θ)<1. These inputs are negligible at a
power rate after division by Y.

For the rest the endpoint z=T^h W and the odd count r before h
determine entry or nonentry and all three labels a,d,v.
With l=3^r/2^h we have Wl/z=1+O(h 2^h/Y) by multiplying the
corrections while all states are ≥Y/2^h. Replace W in both the
weight and the mark by z/l, with total error O(h 2^h/Y) before
the factor 2^(−e). The remaining test apart from the centered
trit is a function of z,r bounded by 1/Y. It may be defined by
continuing from z and ignoring visits strictly before h. Restore
the discarded inputs in this test at the previous power cost.

On each interval of length 2^h the centered trit estimate bounds
the sum over odd W by O_D(2^h h^(−D)/Y). It applies to either
centered trit here by the proof of PR 218 §7, where only the
zero sum over the three lifts and boundedness are used. Thus
the shell costs O_D(2^(−e) m^(−D)) including the factor.
All choices of test and signs at the output cells were free,
giving a sum of norms after grouping within shells.

For the second assertion of (5), sources of these terms have
m+e≥R−O(1). Sum the preceding bounds over m≥R/2. For smaller
m use the absolute geometric tail in e and O(1) reciprocal
mass per shell. The same splitting handles the replacement
errors. This proves (5) with no factor for the number of sites.

## 4. A renewal estimate across the source octave

For an individual label the clock d has a lower bound b_a,
so the following expansion has no missing term at minus infinity:

    F_a(d,v) = sum_{j≤d,w} K_{d−j}(v−w) E_a(j,w).

It also follows by finite iteration, since at a fixed depth the
mass over v is finite by the product formula and the unrestricted
sum of inverse weights. Let B_a be the sum over j,w of E_a(j,w)
in BL testing. This is a positive measure: summing F_a(d,v)
over v gives the partial sums through j≤d. They converge weakly
by compactness and (5). Total masses are summable over a.

We record why B_a has no atoms. At a fixed a the first-entry
sources are a subset of the first visitors to a. With the
translation of marks by λ b_a−c_a and the depth shift b_a,
their limiting measure is dominated by the fixed-target limit
of PR 219 §§1–4, which gives zero mass to singletons. This uses
only the atomlessness argument, independent of any atom floor.
Concretely, the domination follows by summing the inequality of
source measures over all total division counts at fixed depth,
then taking weak limits against nonnegative continuous tests.

Fix any constant C. In the strip |v−λd−L|≤C we have

    sum_a [ sum_{d,v in strip} ‖F_a(d,v)−g_L(d)B_a‖
      + sqrt(L) sup_d sum_{v in strip at d} ‖F_a(d,v)−g_L(d)B_a‖ ]
        → 0.                                                       (6)

Here the strip restriction concerns pairs (d,v). To prove this,
consider one term j,w and put r=w−λj. At k=d−j≥0 the kernel
is evaluated at integers within C of λk+L−r. For real H,

    sum_{k≥0} sum_{|u−λk−H|≤C} K_k(u) ≪_C 1,
    sup_{k≥0} sum_{|u−λk−H|≤C} K_k(u) ≪_C (1+H)^(−1/2) for H≥0.     (7)

Indeed K_k(u)=binom(u−1,k−1)2^(−u) for u≥k≥1. For
|u−2k|≤k/2 Stirling gives the bound
C' k^(−1/2) exp(−c(u−2k)²/k), and outside use exponential
tails in k+|u−2k|. For H large positive, k between half and
twice H/μ contributes a Gaussian sum about H/μ of width
O(sqrt(H)), and other k cost exponentially little. For bounded
or negative H the large-k tail is exponentially small. Include
k=0 separately.

For fixed j,w and each strip location the kernel can be replaced
by g_L(d) with errors tending to zero in both norms in (6).
On |d−L/μ|≤A sqrt(L) this follows by the span-one local central
limit theorem with mean two and variance two, since both shifts
are fixed and the strip width is bounded. Outside, the preceding
Gaussian and exponential bounds make both errors arbitrarily
small by increasing A. In particular g_L has bounded sum and
bounded sqrt(L) times supremum.

For r≤L/2, (7) gives uniform domination for both norms using
H=L−r. For r>L/2, even losing sqrt(L) is harmless by (5).
Truncating the absolutely summable errors now proves (6).
This smoothing step is needed when d is large but the observed
log size L is small compared with d.

## 5. Removing the smoothing and computing densities

Choose C large enough in (6) to contain all cells for which
t∈I and t+v−λd∈[L,L+1), with a unit margin. Test on

    t∈[L+λd−v,L+λd+1−v)

using either weight one or 2^(t+v−λd−L). These implement
respectively 1/W and 1/X. Upper and lower Lipschitz cutoffs
of width η have norms O(1/η). The cost against the model
measures in both error norms is bounded by a constant times

    sum_a sup_u B_a([u−2η,u+2η]).

This tends to zero by atomlessness and summable masses.
Apply (6) at fixed η, then let η decrease. The intervals tile
the line as v varies. The second weight on the unique relevant
interval is 2^{frac(t−L−λd)}. This proves (4).

The Gaussian sum ∑_d g_L(d) tends to 1/μ by rescaling about
L/μ. The phases L+λd modulo one are asymptotically uniform
under these weights. Indeed on a fixed square-root window
approximate the rescaled Gaussian by steps, and on each step
use the bounded geometric sums for any fixed nonzero integer
frequency since λ is irrational. Tails are uniformly small.
The integral profile for each label is continuous by
atomlessness and has phase average |B_a|/ln 2. Thus the
octave densities converge to |B_a|/(μ ln 2) with summable
absolute errors over labels. Summing preceding dyadic octaves
gives the same natural densities. In particular no mass is
lost to an entry site going to infinity.

## 6. A deadline that follows the orbit

For the targets of §1, even the ordinary shortcut deadline
can be moved with the target. For real z define

    D_j(z) = l_j + 2L/μ + λ sqrt(2L/μ³) z.

The number divided by X of odd starts in the octave visiting
y_j by D_j(z) differs from

    |P_j| Φ(z)/(μ ln 2)

by o(1) uniformly in finite j and real z, where Φ is the
standard normal distribution function. In fact the shortcut
arrival is l_j+v with v=L+λd+O(1) uniformly by the common mark
interval. A bounded shift of the cutoff in d costs o(1) by
(1)–(2). Truncating the phase-averaging calculation at
d=L/μ+sqrt(2L/μ³) z gives the result for each fixed z, with
uniformity in j by summable label errors and tails. Monotonicity
and a finite normal-quantile grid give uniformity in z.

For example, if j=j(X) tends to infinity and l_j/sqrt(L)
tends to infinity, a deadline 2L/μ+O(sqrt(L)) captures o(X)
starts even if the full basin has positive density. A fixed
anchor Gaussian approximation with the unshifted center would
then give a wrong answer. The subtraction of l_j is essential.

## Checks and boundaries

For a finite arithmetic check use the 42 distinct odd sites
of the path from 27 through 1 as the target set. Among the
4096 odd starts below 8192, 2770 had negative relative odd
count and 2594 had negative relative shortcut time. Continuing
from the first site to every later site gave 60,873 comparisons
of both predicted clocks with direct first hits. This checks
the indexing only. The finite path is not an escaping orbit.

The first-entry proof works for the mirror with the sign
reversed in the product and the trit mark. The same distinct
segment estimate bounds the product and the affine test still
has small error. For +5, inverse steps giving nonpositive
sources require a finite boundary correction. The proof uses
no exclusion of nontrivial cycles and does not exclude escape.
It describes what incoming traffic along an escaping orbit
would have to look like after shifting both clocks. It supplies
no bound forcing the orbit itself to turn back.
