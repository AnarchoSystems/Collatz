# Detecting the diagonal by divisibility after cyclic splicing

Paper proof, 16 December 2026. This gives a specific arithmetic test
for the [three-window tensor](tensor-windows.md). Its inputs are
pieces of one lap. There is no lookup of dates in the test.

## The finite test

For the shortcut with odd translation b, let a positive simple cycle
have period t and a odd inputs. Write

    D = 2^t − 3^a,    d = |D|/gcd(D,b).

For a parity word w of length k with h ones write C(w) for the correction
in 2^k y = 3^h x + b C(w). Thus

    C(uv) = 3^(number of ones in v) C(u) + 2^|u| C(v).

The cycle equation gives d | C(w) at every rotation of the lap.
For fixed k,h the range of C has diameter

    W(k,h) = (2^(k−h)−1)(3^h−2^h).

Moving a one past an adjacent zero to the right increases C by a
positive power-of-two times a power of three. The extrema occur at
all ones first and all ones last, giving the formula. C is injective
at fixed k,h since −C/3^h modulo 2^k recovers the starting residue
for translation one. Indeed each word is realized by one residue,
by induction lifting through the odd coefficient 3^h of the prefix.

Fix three positive lengths summing to t. At date i cut the lap into
A_i B_i C_i (here C_i denotes a word). Retain dates for which **each**
piece of length l and weight u satisfies

    W(t−l,a−u) < d.                                           (1)

Then among retained dates, for arbitrary i,j,k,

    A_i B_j C_k has weight a and correction divisible by d
         if and only if i = j = k.                            (2)

**Proof.** Any two weight-a words passing divisibility and sharing
one such piece at the same place agree throughout. First rotate to
put that piece first. Divisibility is preserved since for a split uv,
2^|u| C(vu) − 3^weight(u) C(uv) = D C(u), and d is coprime to six
(for a≥1). After canceling the common prefix, the two complementary
corrections agree modulo d. Condition (1) makes them equal as integers.
Injectivity finishes. Apply this first to two original rows sharing
one column. Equal lap words give the same start by D x = b C(w), so
each column identifies its date. Now compare a passing splice to row i
using its first piece. Equality of the remaining pieces forces j=k=i.

## More than half the lap for the ordinary map

Assume [LogBound](../Ratio.lean), t ≥ 400000, b=1. Use cuts at
floor(t/3) and floor(2t/3). **More than 51% of all dates satisfy (1)**,
with no restriction on the maximum state.

Indeed 3^a < 2^t so a < .631t. If the complement has h ≤ .568t ones,
its width is at most

    2^(2t/3 + 1) (3/2)^h < 2^(.999t + 1) < 2^t/t^15 ≤ d.

Here log₂(3/2) < .585. The penultimate inequality holds at 400000
by direct integer comparison and the log gap increases thereafter
since .001 > 15/(t ln 2).

For one fixed piece length l, call a starting position bad if the
complement has more than .568t ones. Any two bad intervals each
contain more than l−a+.568t zeros. Since only t−a zeros exist,
their overlap is greater than 2l−a+.136t > 0. As l < t/2 their
circular separation is less than

    a−l−.136t ≤ (.631 − 1/3 − .136)t + 1 = B.

All bad starts therefore lie in one arc of length at most B.
Indeed unwrap around one such start into [−B,B]. The extremes
must be at distance ≤ B on the line since 3B < t. Empty sets
also satisfy the count. Each of the three positions excludes at
most B+1 dates after shifting back to the row origin. At least
t−3(B+1) = .515t−6 dates remain, proving the claim.

## Fixed weights and polynomial tests

In a set of N retained rows with the same three weights, the
correction of a splice has form X_i+Y_j+Z_k modulo d, by composition.
Every pair sum, for example X_i+Y_j, takes N² different residues.
Indeed cancel the contribution of the fixed third piece and use
(1) on the other two. Rotate first if needed. Thus d ≥ N².
For fixed k there are N² distinct residues with exactly one hit.
An exact complex polynomial in the canonical residue, or in its
d-th root of unity, giving the test must have degree ≥ N²−1 by
root counting. This does not bound a sparse polynomial's term count.

Large fixed-weight sets are guaranteed under bounded range M/m ≤ R
for fixed R. For a piece from x to y, u−l log₃2 equals log₃(y/x)
minus the sum of log₃(1+1/(3z)) over odd inputs z. The latter is
bounded by (1+ln R)/(3 ln 3) by distinctness and the harmonic sum.
Thus each of the first two weights has O_R(1) choices and the
third is determined. One group has Ω_R(t) dates. For an unrestricted
range the >51% theorem keeps the weight test in (2).

## Arithmetic tensor consequence for Fourier tests

Take N=2^n rows from a fixed-weight group along any growing family.
Try a sum of r characters of the correction modulo d with arbitrary
complex coefficients. Each term separates over the three indices.
Suppose the resulting array is dyadic with s fractional bits and
differs from (2) by an entrywise multiple of 2^q in the integers
plus a residual of Frobenius norm o(√N), q≥1 and s/q → 0. Then

    r ≥ N^(1−o(1)).

This uses the two-point case of the [arithmetic tensor geometry
preprint](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex)
as an external theorem. Contract the third index against independent
uniform signs. The expected squared residual norm stays unchanged
by cancellation of cross terms. Choose signs attaining at most the
expectation. The target becomes a signed identity. Correct row signs,
preserving both arithmetic conditions. The approximation has matrix
rank ≤ r, hence is the image of one wire of dimension r at distance
one. The two-error bound applied to the n-th tensor power of the
binary identity gives log₂ r ≥ n−o(n). This step works equally for
any sum of r separated terms. The finite polynomial and splice
results above do not require the preprint.

## Scope

The missing direction is a construction with substantially fewer
terms and both error guarantees, or another use of the divisibility
test. The full character sum costs d terms. A simple cycle for a
different b can pass all the finite tests. An escape does not close
the lap and need not give a single diagonal hit. See the
[adversarial checks](../../obstructions/splice-syndrome/).
