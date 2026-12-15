# How often can unrelated stretches of an orbit copy each other?

**Paper theorem, qualitative.** Consider shortcut Collatz, with steps x/2
and (3x+1)/2 according to parity. Logs are binary. Write

    λ = log 3,    β = λ − 1,    h_i = log(x_i + 1).

Fix any ε,R > 0 and integer b ≥ 0. Two distinct dates i,j are neighbors if

    sum_{min(i,j) ≤ t < max(i,j)} 1/h_t ≤ R.

Thus around a nearly level stretch of H-bit inputs the radius is about
RH steps. Call i matched if some neighbor j of the same parity has
at most b mismatches between their next ceil(ε h_i) parity bits,
starting at i and j. The words may overlap. The partner, pattern and
mismatch positions can vary freely at every date.

In the first N dates of an escaping positive orbit let A be the odd count.
Both starts must be in the prefix, but words may extend beyond it.
Let M and J count matched dates and matched odd dates respectively.
Then

    M + β J ≤ 2β A + o(A).                                        (1)

If only earlier partners are allowed, the factor 2 drops to 1.
Both bounds apply also to a circular lap of cycles as the minimum tends
to infinity (for earlier partners, measure distance backwards along the
lap). In particular at least

    1 − 2β/λ = 2 log₃ 2 − 1 = 0.26185...

of odd dates asymptotically have **no** match, and at least log₃ 2
have no earlier match. For b = 0 this is uniqueness of the low
ceil(ε h_i) binary digits among neighbors. Equal k-bit parity words
are equivalent to congruence modulo 2^k by induction, since each common
branch has odd numerator slope and divides differences by two.

This concerns arbitrary irregular copies. In particular there is no
fixed list of periods or bound on how many different patterns arise.

## 1. Charging only the uncopied letters

Use [the distinct correction estimate, equation (1)](translates-and-defects.md)
from PR #163. In a length L ≤ Cn segment starting at x ≤ 2^n with all
values including the endpoint ≥ 2^(ηn), cut into a bounded number
of pieces. Then

    L ≤ log x + sum over distinct pieces w of log max(1,c(w)) + o(n), (2)

where processing w of length l and weight a gives 2^l y' = 3^a y + c(w).
Constants C,η > 0 and the cut bound are fixed. Dropping the initial
3-adic saving and retaining the full corrections only weakens that estimate.

A detail about the small-sum input flagged there. On the stabilized
subsequence, distinct monomials have pairwise ratios that never take
any fixed rational value infinitely often. For fixed nonzero rational
coefficients a vanishing relation on an infinite subsequence would have
a fixed minimal vanishing subsum there after restriction. Dividing by
one term and applying nondegenerate S-unit equation finiteness forces
a fixed ratio infinitely often. Hence no fixed rational hyperplane
recurs. For an exponentially small sum relative to its largest term,
replace that coordinate at infinity by the sum, fixing the maximizing
index on a subsequence. Use the coordinate forms at 2 and 3. The norm
product is exponentially small by the S-unit product formula, and the
projective height is at most exponential in n. The Subspace Theorem
would give a recurring hyperplane. This supplies the estimate used
in #163, including when several terms have equal growth rate. The
one-term case is immediate. See [Weaver, §§2 and 5](https://rstation.ai/problems/collatz/papers/173)
for the Diophantine inputs and this method. The remaining basis exchange
and translation argument is as in #163.

Give each bit weight 1 for zero and λ for one. The correction of a word
is at most l times 2 to its total weight, by summing the contributions
of each odd letter. Suppose a bounded number of disjoint target
intervals are copies of earlier intervals each ending at or before
its target starts. Sources may overlap and themselves contain copies.
Let F be the remaining positions. Then

    weight(targets) ≤ log x + β·(odd count in segment) + o(n).    (3)

Indeed partition into targets and maximal intervals of F. Trace a
target back to its source, splitting at partition boundaries and
recursing on pieces in earlier targets. Depth and branching are bounded
by the partition size. All leaves lie in F. Cut F at all leaf endpoints
and subdivide each target according to the resulting source atoms.
Now every piece is a copy of an atom in F or is itself such an atom.
The total number of pieces is bounded independently of n. The sum in
(2) costs at most weight(F) + O(log(n+2)), proving (3) by subtraction.
Only the leaves need common refinement, so overlapping sources cause
no iterative propagation of cuts.

## 2. Arbitrary partners in a window

Within the same segment compare length k = ceil(α n) words entirely
inside it for any fixed α > 0. First mark starts with an earlier match
within b errors, ignoring the neighbor restriction. Read marked starts
from left to right, retaining a start whenever the previous retained
length-k interval has ended. These disjoint intervals cover every mark
and number at most C/α.

In each retained interval fix one earlier witness of lag d. Remove the
mismatches. Each of at most b+1 remaining runs agrees with its translate
by −d. Fix a small ρ > 0, m = ceil(ρ n), and D the smallest positive
multiple of d at least m. Discard up to D−d initial letters of the run.
Every remaining letter equals the letter D places earlier by chaining
the original equalities, including the final step into the source.
Split the remainder into chunks of length at most D. Each has a source
wholly before it, and there are boundedly many chunks since D ≥ m.
Thus (3) bounds the weight of marked starts up to at most

    λ(C/α) [b + (b+1)m]

additional weight. Taking ρ arbitrarily small gives (3) for the marks
themselves, with a uniform o(n) error.

For either direction, consider starts with a match within b errors,
requiring equal starting parity. Those without an earlier same-parity
match within 2b errors map injectively to later witnesses. Otherwise
two such starts sharing a witness would be within 2b errors of each
other. Their images have an earlier match within 2b errors and preserve
the weight. This costs at most twice the one-sided bound.

## 3. Random cuts in a variable clock

On a high tail let τ_0 = 0 and τ_(i+1) = τ_i + 1/h_i. Cut the dates
into consecutive chunks according to the bins of width Q > R in τ,
with offset uniform in [0,Q). Truncate at the prefix boundaries.
Since |h_(i+1) − h_i| ≤ 1 and heights are high, the absolute change
in natural log height is ≤ 2/h_i. Thus for n the initial h of a chunk,
all heights through its endpoint are between c n and n/c, with
c = exp(−2(Q+1)), and its length is at most (Q+1)n/c.
This supplies the fixed constants for (2), say η = c/2 at large height.

The expected sum of initial heights n is at most h_0 + 2N/Q.
Indeed each internal start i costs h_i with probability at most
1/(Q h_(i−1)). Also each marked date loses its one chosen witness
across a bin boundary with probability ≤ R/Q. Discard these dates.
In each chunk use k = ceil(α n) with 0 < α < ε c, so truncation
preserves the mismatch bound. For pairs in the same chunk one or both
words may run past its end. For earlier witnesses only the final k
starts need be discarded. For either direction a single late witness
can serve many starts, so the following detail matters.

Among marked starts outside the final k dates, count those with an
earlier same-parity 2b match outside those final dates. All remaining
ones inject into their later witnesses as in §2, including at most k
images among the final dates. This uses the actual words extending
beyond the cut for the triangle inequality. Thus the loss is at most
2λ k in weight per chunk in either version.

Take α also ≤ 1. For fixed Q, sufficiently high on the tail, the
errors o(n) are at most n and the end losses are O(n) with absolute
constant. Summing and taking expectations bounds the matched weight by

    f β A + O(h_0 + (1+R)N/Q),

with f = 1 or 2 as appropriate. For an escape the discarded initial
prefix and dates within clock distance R of it have finite size since
h_i ≤ h_0 + i. Also N ≤ 2A + O(1) from the branch growth bounds.
Let N grow first, then Q. For a cycle with sufficiently high minimum,
repeat its lap many times. All selected witnesses occur inside the
repeated string except within clock distance R of the two ends.
Divide by the number of laps and take the same limits.

## Remaining gap

For the mirror and fixed +5 translation the shortcut slopes, parity
congruence and clock bounds persist at high inputs. Absolute corrections
gain only a fixed factor per piece, and the translated estimate covers
both signs. Thus this argument has no sign discriminator. It permits
trajectories with few matches. The missing step is a mechanism forcing
enough recurrence, or a descent argument for the locally unique dates.
No effective threshold or Lean verification is claimed.
