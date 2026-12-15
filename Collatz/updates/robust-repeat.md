# Separation of early parity windows after deleting runs

Let λ = log₂ 3, β = λ−1 and

    A = (1 + 1/√λ)² = 3.21955…

**Paper result subject to the distinct-correction estimate (D)**
in [DistinctCorrections](../Shared/DistinctCorrections.md).
A proposed proof of the required version of (D), including the small-sum
step, is in [PR 185, §5](https://github.com/AnarchoSystems/Collatz/pull/185).
There is no Lean certificate here.

Let x be any escaping positive integer orbit of shortcut Collatz. For
every 0 < a < A and fixed integer p ≥ 1 there is a δ > 0 such that
for arbitrarily large k the following holds simultaneously for **all**
pairs of k-bit parity windows starting at integer dates 0 ≤ i < j ≤ ak.

* It is impossible to keep more than (1−δ)k letters of each window
  in at most p corresponding runs, matching exactly in order, with
  every source run starting strictly earlier in absolute orbit time
  than its target run. The two gaps between successive runs may have
  different lengths. Overlap is allowed.

In particular, at those scales the positions where any pair differs
cannot be covered by p−1 intervals of total length < δk. For any fixed
b, if r_b(k) is the shortest prefix containing two distinct starts
of length-k windows at Hamming distance ≤ b, then

    limsup r_b(k)/k ≥ 1 + A.

Indeed use p=b+1. A diagonal choice gives scales on which the minimum
Hamming distance among the first floor(ak)+1 windows tends to infinity.
For edit distance ≤ b, the same exclusion holds for pairs with j−i>b,
since each alignment then retains strict chronological order between
partners. Adjacent windows always admit two edits by shifting.

The constant is uniform in p, though δ and the scales need not be.
For exact equality alone PR 185 gives a stronger bound. In contrast
to [local repeats](local-repeats.md), there is no restriction on
elapsed time in a height-dependent clock. The
[synchronized islands estimate](https://rstation.ai/problems/collatz/papers/276)
allows general starts with a local equal-weight hypothesis. Here the
discarded stretches need no such balance, but the result concerns
early windows of a single escape at selected scales.

## The higher copy cannot pass through a zero

Suppose the assertion fails for a,p. At every large k there are two
windows as above losing o(k) letters each. Indeed the minimum lost
fraction then tends to zero. Fix 1/A < c < 1/a. For each positive
rational u take these witnesses for k=floor(cun) at integer scale n.

Use a common diagonal subsequence. The linearly interpolated log₂ x_t/n
at dates t/n converges locally uniformly to h ≥ 0, with h(0)=0 and
secant slopes in [−1,β], since step increments are −1 or β+o(1).
For every chosen u all scaled starts and run endpoints converge, padding
with empty runs if needed. Denote the limiting starts by i ≤ j and
length by l=cu. We have j ≤ acu < u. The retained runs partition
[0,l] in relative coordinates in the limit, because all losses vanish.

On this interval

    h(i+r) − h(j+r) = h(i) − h(j).

Indeed equal parity steps have equal limiting increments, with total
error o(n) before normalization by escape (discard a fixed initial
segment, then bound the remaining step errors uniformly). The gaps
cost o(n). Thus one fixed copy, say the one starting at t in {i,j},
is weakly higher throughout.

In fact h(t+r)>0 for 0 ≤ r < l. Otherwise both heights vanish there.
Choose a limiting run containing r with a positive length remaining
to its right, using the next run at a cut. At finite scales the
corresponding suffixes agree for that remaining length times n plus
o(n) steps. Their two starting integers are distinct by escape and
strict precedence, even if the limiting lag vanishes. Their difference
is divisible by two to the number of agreeing steps, since each step
multiplies the difference by 1/2 or 3/2. This contradicts both
starting heights being o(n) in logarithms.

## Charging a copy to the unused past

Mark the union of the open target intervals (j,j+l) for the chosen
rational witnesses. Write S(v) for the marked length before v and
F(v)=v−S(v). Both are nondecreasing and 1-Lipschitz. On any component
(s,z) of {h>0} we have

    v−s ≤ λ F(v)                     (s < v ≤ z, v finite).       (1)

Here are details to justify using (D) despite gaps and overlapping
copies. For s<w<v<z approximate S(v) from below within ε by a finite
union of clipped target intervals. Realize these witnesses together
and trim overlaps, keeping the matching portions of each. The finitely
many omitted gaps cost o(n). Each remaining target piece is an exact
translate by an integer lag d>0. To separate source and target, use
the least multiple D of d at least ρn. Drop the first D−d letters
(or the entire piece if shorter), losing less than ρn per piece.
The remaining letters agree with their translate by −D by chaining
the original equalities. Cut into chunks of length at most D.

Each chunk now copies a range ending by its start. Trace these ranges
back through earlier chunks to uncovered letters. There are boundedly
many cuts for fixed ε and ρ since the number of chunks is bounded
and every backward step decreases the chunk index. Split uncovered
ranges at all resulting endpoints and propagate these cuts to copies,
including the cut at floor(wn). Thus the interval from floor(wn)
to floor(vn) is tiled by boundedly many words whose distinct lengths
(counting each distinct word once) sum to at most (F(v)+2ε)n for
small enough ρ and large n. Originals may precede the interval.

Heights on this interval have a positive linear logarithmic floor.
The correction of a word of length m is at most 3^m, so (D) gives
v−w ≤ h(w)+λ(F(v)+2ε). Send ε to zero and w down to s, then use
continuity at finite z. This proves (1).

Apply (1) at the **end of the higher copy**, which could be the
earlier one. Since t ≥ s and t+l ≤ j+l,

    l ≤ t+l−s ≤ λ F(t+l) ≤ λ F(j+l) = λ F(j).                    (2)

The last equality uses the entire marked target. This is why even
a large number of fixed cuts does not divide the final constant.

## Optimization

Let m=inf S(v)/v over v>0. By (2), m<1. The infimum can be approached
at unmarked positive dates, since S(v)/v is nondecreasing on each
marked component. A component starting at zero has ratio one.

For an unmarked date v>0 take rational u increasing to v from below.
Then j<u<v and necessarily j+l≤v. By (2),

    j ≥ l/[λ(1−m)],     S(v) ≥ S(j)+l ≥ m l/[λ(1−m)] + l.

As l tends to cv this gives m ≥ c(1+m/[λ(1−m)]), in particular m>0.
But then

    1/c ≥ 1/m + 1/[λ(1−m)] ≥ (1+1/√λ)²

by Cauchy–Schwarz, contradicting the choice of c.

## Boundary

The argument survives for escaping positive paths of the mirror
and +5 maps with the corresponding (D), since a fixed translation
only changes absolute correction costs by O(1) per tile. It cannot
distinguish the sign. Cycles repeat at a fixed lag and are outside
the escape hypothesis. Nothing here forces an escape to have early
approximate copies at every scale. That converse would be needed
to turn this exclusion into a descent argument.
