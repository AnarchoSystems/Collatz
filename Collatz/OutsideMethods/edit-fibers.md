# How expensive is one Fourier test of the cycle equation?

Informal results, 16 December 2026. Use the shortcut correction and
reduced modulus d from [cycle splicing](splice-syndrome.md).
A test here has one fixed list of complex characters and coefficients

    F(c) = sum_{j in J} b_j exp(2πi j c/d).

The input c is the full word's correction. The word length and number
of odd inputs are fixed. The target is 1 at residue zero and 0 elsewhere.
The cost r counts nonzero frequencies including the constant if present.
Algorithms allowed to branch on the word can have quite different costs.

## 1. Sampling only a prime fiber

Write d = q p with p an odd prime. No coprimality between p and q
is required. Suppose the observed corrections include M ≥ 2 distinct
residues divisible by q, including zero. Then

* exact testing requires r ≥ M,
* even a nonconstant rational output on those M residues requires
  2r > M, irrespective of how large the denominators are.

For the first claim restrict to c=qz. Frequencies combine modulo p.
A nonzero sum of s characters on the prime group has at most s−1
zeros by [Tao's prime cyclic uncertainty principle](https://arxiv.org/abs/math/0308286).
This also says that every square Fourier minor is invertible.

For the second, assume 2r ≤ M. For s surviving terms the first s
observations uniquely determine their coefficients, placing them
in the p-th cyclotomic field by matrix inversion. Apply any Galois
automorphism taking the primitive root to its u-th power. The new
sum agrees on the M rational observations, so their difference
has at most 2s frequencies and at least 2s zeros. Hence the sums
coincide everywhere. Their supports agree under every nonzero
multiplier u. A nonconstant sum requires at least p−1 frequencies,
impossible since s ≤ p/2. The zero sum is already constant.

**Mixed errors on splices.** For prime d and N ≥ 2 rows of the same
three weights, take all N³ splices satisfying the width hypothesis.
There are M ≥ N² residues by pair injectivity. A dyadic F with
2r ≤ M must be constant there. Even after subtracting arbitrary
entrywise multiples of 2^v, v ≥ 1, the squared residual from the
diagonal is then at least N(1−1/N²). Indeed the distances of a
constant to the two target classes sum to at least one, and the
classes occur N and N³−N times. Minimize the weighted sum of their
squares. Thus relative error tending to zero forces r > M/2.
This improves the previous near-linear lower bound for this prime
case without using the arithmetic tensor preprint. The result is
specific to a scalar Fourier test.

## 2. A larger domain of edits

Now require a test on **all** weight-a words of length t. Assume
an ordinary simple cycle, [LogBound](../Ratio.lean), and a prime
divisor p of D=2^t−3^a with cofactor q=D/p satisfying

    log₂ q = o(√t).

Along any such growing family the exact test requires

    r ≥ 2^((H₂(log₃ 2)−o(1)) t).

This rate is sharp in the exponent. On the finite set of observed
residues, ordinary Vandermonde interpolation in exp(2πi c/D) uses
at most binomial(t,a) consecutive frequencies. The larger domain
is essential. This exponential bound is not claimed on just t³
splices. Nor is the prime factor hypothesis known for such cycles.

**Short steering segment.** Put α=log₃ 2. We need s=o(t) pairs,
each 10 or 01, whose corrections together cover every residue
modulo q. For q=1 use no pairs. Otherwise q is coprime to six.
Here is a quantitative improvement of [paired mixing](paired-fourier.md).
At each nonzero Fourier frequency the magnitude is the product
of |cos(πr_j/q)| for residues r_j proportional to 4^j 3^(s−1−j).
Use centered representatives. In each block of L=1+ceil(log₃ q)
positions some |r_j| ≥ q/7. Otherwise 3r_(j+1)=4r_j holds over the
integers, since the discrepancy is a multiple of q smaller than q.
Then 3^(L−1) divides the first nonzero representative, impossible.
So each block costs a factor at most cos(π/7)<.91. Take
s=8 L ceil(log₂ q). Since .91^8 < 1/2, Fourier inversion gives
strictly positive mass at every residue. Thus O(log² q) pairs suffice.

**Long edited segment.** Start the lap at its minimum m. Set
l=ceil(32 log₂ t), k=t−l and keep the first l letters unchanged.
Write h for the ones in the remaining k letters V. Since V ends
at m and starts at x≥m,

    3^h x + C(V) = 2^k m,    h ≤ αk,    C(V) ≤ 2^k t^16 < D.

Here m ≤ t^16 follows from LogBound and the cycle charge estimate
in [the range notes](../RANGE.md). Also a/t → α by multiplying
the step ratios. The total log correction is bounded by one third
of the harmonic sum through t in natural logs by distinctness.
Hence h/k → α.

Replace V by a core of length K=k−2s and weight H=h−s followed
by the s steering pairs. For all sufficiently large t, 0<H<K.
There are at least binomial(K,H)/K cores in which every suffix
of length j has weight ≤ j H/K. Indeed cut a circular word after
a minimum of cumulative ones minus the linear trend. The resulting
prefix discrepancies are nonnegative, and each orbit has ≤ K words.

The appended pairs can force C(new V) ≡ C(V) modulo q because their
coefficient is 2^K, a unit. Every suffix of the new V containing
the entire steering segment has weight at most α times its length.
This follows by linear interpolation between s ≤ 2sα and h ≤ kα
using the core suffix bound. Within the pairs a suffix of length j
has at most j/2+1/2 ones. Hence for every suffix of length j and
weight u, 3^u / 2^j ≤ √3. Each one contributes at most √3/2 to
C(new V)/2^k by looking at the suffix strictly after that one.
Thus C(new V) < k 2^k < D for large t.

Different cores give different corrections by fixed-weight injectivity.
The full corrections differ by 2^l times the suffix differences.
They are distinct modulo D and all zero modulo q. Include the
original lap to supply zero modulo D if necessary. Part 1 and the
binomial entropy estimate finish the proof.

## What this leaves open

The finite result applies to either sign and any odd translation
with the specified reduced modulus. The large-domain theorem uses
a positive unit translation, a minimum bound and a factorization
assumption. The steering argument has no such cycle assumption.
None forces a second valid cycle or rules out escape. See the
[finite witnesses and failure modes](../../obstructions/edit-fibers/).
