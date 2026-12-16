# Arithmetic tensor geometry on three parity windows

16 December 2026. Paper argument. The mixed-error lower bound below
uses the [OpenAI preprint, introduction and planar two-error theorem](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex)
as an external input. The matching construction and the finite
obstructions are independent of that input.

## A target made from actual orbit data

Take N = 2^n sampled dates, with three successive disjoint k-bit
shortcut parity windows A_i, B_i, C_i at each date i. Assume the
states at the beginning of each respective window are distinct
across the dates and in a known interval of width < 2^k per column.
This holds for N phases of a simple cycle with 2^k above the maximum,
or a finite sample from an injective escape with suitable k.

Each column identifies i. Indeed for translation b, a word with a odd
steps and correction c gives 2^k y = 3^a x + b c, fixing x modulo 2^k.
The three lists can each be relabeled locally. Thus on the three lists

    T = sum_i A_i ⊗ B_i ⊗ C_i

(with words denoting basis vectors) is the binary three-party
diagonal to tensor power n, up to three independent permutations.
Put the parties at the vertices of a unit equilateral triangle.

Suppose along a growing sequence T = Z + G + L where

* Z is a sum of 2^o(n) local linear images of products of pairwise
  wires. Its entries lie in 2^(−s) Z for integer s ≥ 0.
* G is entrywise divisible by 2^q in the integers, q ≥ 1 and s/q → 0.
* The Frobenius norm of L is o(√N).

The preprint implies some summand has total log₂ wire dimension
≥ 3n/2 − o(n). Local permutations preserve both error conditions.
This lower bound concerns simultaneous errors, including cancellations
between summands. A scalar congruence for a single trajectory would
supply only one entry of the required identity.

## A matching upper bound even without arithmetic

For clarity, arbitrary local linear maps can attain 3n/2 + o(n)
exactly reproducing T with zero error. Here is the elementary
progression-free construction. Take m = 2^d, B = (2m)^d. Among
d-digit base-2m integers with digits below m, choose the most populated
level of squared Euclidean digit norm. Its set S has size at least
m^d/(1+d m²). It has no nonconstant three-term arithmetic progression
because addition and doubling are carry free and a sphere contains
no proper midpoint of two of its points.

Use three wire labels x,y,z in [0,3B), one per edge. Retain the
triangles (x,x+r,x+2r) for 0 ≤ x < B, r in S. Each vertex sees
two incident labels, which specify at most one retained triangle.
Map that local pair to its triangle index, killing unused pairs.
There are no spurious triangles. The three differences y−x, z−y,
(z−x)/2 must all belong to S, so they agree. One can retain any N
of these triangles. Choose the least d with B m^d/(1+d m²) ≥ N.
Then n = 2d² + O(d+log d), so the total cost is
3 log₂(3B) = 3n/2 + O(√n). Lookup of the orbit dates is free in
this model. Consequently the leading cost of T by itself cannot
distinguish a counterexample from an arbitrary injective sample.

## Where an actual contradiction could enter

One would need a construction specific to the putative counterexample
with cost ≤ (3/2−δ)n, δ fixed, satisfying the three error conditions.
In particular, checking the affine evolution by transmitting two
complete date indices on a path already costs 2n. Even a bijection
between parities and residues in each window buys no saving in this
construction. The [finite experiments](../../obstructions/tensor-windows/)
test whether several much cheaper congruence checks can cancel one
another's errors. They fail on three samples. The same relabeling
works for the mirror and +5 and supplies no cycle or escape exclusion.
