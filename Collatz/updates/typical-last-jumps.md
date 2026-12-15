# The largest last jump to a typical target

15 December 2026. **Paper bounds with a Lean coding lemma.** How
large a physical predecessor can occur on the way from a small
integer to a given target? The question at a fixed target, in
particular at 1, is still open. Here the target varies. The result
also supplies the exceptional set in the companion
[physical parent tail theorem](physical-parents.md).

Let T halve evens and take (3x+1)/2 on odds. U runs from odd to odd.
For an odd unit a (3 does not divide a), let J_a(M) be the largest
exponent e of an edge 3x+1 = 2^e a immediately before the first
U-visit to a from any positive odd start ≤ M other than a, or zero
if none. This is the statistic of
[Wren, paper 105, §2](https://rstation.ai/problems/collatz/papers/105).
All logs below are binary.

Take a uniformly among odd units in [N,2N]. Uniformly for
N ≤ M ≤ N^1.01 and real u ≥ 0,

    J_a(M) ≥ log(M/N) − O(1),
    Pr(J_a(M) > log(M/N)+u) ≪ 2^(−u) + N^(−0.015).             (1)

Thus the centered variables are tight, even though taking a maximum
over all starts allows arbitrarily long paths. The upper bound
holds separately at each M. A simultaneous version over this range
costs O(log log N) in the upper envelope with probability tending
to one, by taking a dyadic grid, monotonicity and u=3 log log N.
No analytic mixing theorem is needed.

For the lower bound choose the largest admissible e with
x=(2^e a−1)/3 ≤ M. Admissibility is a single parity condition on e
and x is odd. For M/N sufficiently large this gives e within a
bounded distance of log(M/N) and x>a. Otherwise use J_a(M)≥0.

## Late arrivals

Let L=floor(log N), Y=ceil(4 N^(1.012·1.001)). Call a target
late if it lies in [N,2N] and can be visited after ≥ L shortcut
steps from any integer in [1,Y]. There are O(N^0.985) late targets.
In particular all periodic targets in the interval are late.

Indeed set I = T^L([0,Y] ∩ ℤ). At most (L+1)|I| sites in [0,Y]
can be reached this late. This counting argument appears in
[paper 229, §5](https://rstation.ai/problems/collatz/papers/229).
[LateTargets.lean](../LateTargets.lean) checks its coding step
in Std. The theorem encode assigns an image point p and a remaining
time r≤L. For a site outside I, p is the last image point seen and
r is the time left until the next visit to I. The latter is ≤ L
because L steps from the site land in I. The full time from p to
that return can exceed L. For a site in I use the site itself and
r=0. The theorem unique proves that a common code forces equality.
The cardinality consequence and the following entropy bound are
on paper.

A length-L parity word fixes one residue class modulo 2^L by
binary lifting. Words with more than 0.6L ones account for at most

    (Y/2^L + 1) 2^(H₂(0.6)L)

inputs, with H₂(0.6)<0.971. Every other endpoint is at most
Y 3^(0.6L)/2^L + (3/2)^L by affine iteration. Here 0.6 log 3 < 0.951.
Consequently |I| ≪ N^0.9841, leaving room for the factor L+1.

## Counting large jumps without a time factor

For N ≤ Z ≤ Y consider any distribution on positive odd starts
z ≤ Z with every atom ≤ C/Z for a fixed C. Through shortcut dates
0,...,L−1 we have the following estimates.

* The expected number of visits to [N,2N] is O_C(1).
* The expected number of odd-to-odd arrivals there whose preceding
  odd input belongs to the sampled path and whose exponent is ≥ k
  is O_C(2^(−k)), for every integer k≥1.

In fact the length-L parity word is dominated by a bounded multiple
of fair bits, since 2^L ≤ N ≤ Z. Partition starts further into
dyadic shells (W/2,W] with W=Z, Z/2,... . For W≥2^L, the joint
mass of a shell and any specified word is ≤ 3C(W/Z)2^(−L).
For smaller shells together use one bin z≤2^L with the same bound
at W=2^L, restricting the bin to the unassigned starts.

Write S_i = A_i log 3 − i where A_i counts ones before date i.
The true state is between z 2^S_i and z 2^S_i + (3/2)^L.
Hence landing in [N,2N] requires S_i in an interval of bounded
length for a dyadic shell W. For an incoming edge of exponent e
beginning at i the corresponding requirement is instead on S_i
at the predecessor scale 2^e N/3. In the small bottom bin
we use just a one-sided bound.

Under fair bits the expected total visits of S_i to any fixed
interval of bounded length is bounded uniformly in its location.
After first entry, another visit j steps later requires a sum of
j independent increments to be ≥ minus the interval length.
The increments have strictly negative mean, so the resulting
exponential upper bounds for large j are summable. For an edge
of exponent e the bits at i through i+e−1 must be 1 then e−1
zeros. This costs 2^(−e) independently of S_i. Summing over
times, shells and then e≥k gives the two claimed estimates for
the large shells.

For the bottom bin z≤2^L≤N, a visit requires S_i ≥ −2, and
an edge of exponent e landing in the interval requires S_i ≥ e−4
for large N. Even the weaker requirement S_i ≥ −4 has summable
probabilities under the fair walk, by negative drift and the
exponential tail. The e forced bits still cost 2^(−e) independently.
Bounded domination for this entire bin therefore suffices.

For (1) apply the second estimate to uniform odd starts through
M. Each nonlate target with such an incoming exponent is witnessed
at an early time, so the number of these targets is O(M 2^(−k)).
Add the late count and divide by the number of odd units, which
is comparable to N. Rounding the desired cutoff proves (1).

## Controls and checks

The early counts and late estimate work also for the mirror
and +5 on positive paths. The absolute affine error is at most
|b|(3/2)^L for translation b, including −1. For the direct-parent
lower bound replace 1 by b in the numerator. The potentially
exceptional periodic sites are deliberately retained in the late
set. The estimates cover hits on a cycle and along escape, but
do not decide the behavior of any exceptional fixed start.

Finite checks used b in {1,−1,5,7}, L=3,...,13, N=2^L and Y=4N.
For all starts 1 through Y and observation times L through 2L,
3148545 visits at most Y were covered by the image and return
codes. The check looked up to 2L steps after an image point to
capture the next return for these samples. On odd starts the
affine bound passed 1572800 prefix checks and 125612 incoming
edges to the test band passed the odd-step identity. No experiment
estimates the asymptotic constants.
