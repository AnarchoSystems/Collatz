# How soon must an escaping orbit run out of early repetitions?

**Paper theorems with a [Lean finite lemma](../FirstRepeat.lean).**
Read shortcut parities starting at date zero. Let r(k) be the shortest
prefix length containing two occurrences of the same k-bit word,
overlap allowed, as in [Bugeaud and Kim](https://www.cirm-math.fr/RepOrga/3152/Notes/Bugeaud-complsturm3ndRev1.pdf).
Thus r(k)−k is the first *second start*, not the number of factors
found anywhere on the orbit. Logs are binary, λ = log 3, β = λ−1.

On **every escaping positive integer orbit**,

    limsup r(k)/k ≥ 2λ/β > 5.419.                                 (1)

If liminf (log x_t)/t > 0, where x_t is the input after t steps,
then the stronger bound is

    limsup r(k)/k ≥ 1 + (√λ+1)/(√λ−1) > 9.723.                    (2)

If (log x_t)/t → d > 0, replace λ by 1+d in (2). For d = 0 the
ratio tends to infinity by prefix congruence alone. These conclusions
require no algebraicity of the real normalized height. For comparison,
[PR #174](https://github.com/AnarchoSystems/Collatz/pull/174) uses
algebraicity to forbid even isolated proportional repetitions under
a density hypothesis. Here the obstruction is to *uniformly* early
repetitions. The high-growth argument uses the distinct correction
estimate of [PR #163](translates-and-defects.md), discussed below.

## 1. Returning to low heights

For x_0 and x_T both below 2^h, take nonnegative integers a,b with
a+b=T and 3^a ≤ 2^T. All values from 0 through T+a are below 2^(h+b).
Forward from either endpoint this follows for a steps from
x_(i+1)+1 ≤ (3/2)(x_i+1). The b steps before T are covered by
x_i ≤ 2 x_(i+1). Equal length-(h+b) words imply equal residues
modulo 2^(h+b) by triangularity, hence equal states, impossible.
So r(h+b) > h+b+T+a.

[Factors.bridge](../FirstRepeat.lean) checks consecutive starting
positions using [Factors.around](../Factors.lean) and allows one
extra date at the join. The contrapositive plateau and an eventual
growth consequence fastInitial are checked there as well.

When the lower growth rate is zero take T tending to infinity with
h=o(T) and a=floor(T/λ). This gives (1). When the growth rate tends
to zero the maximum log height through Ck is o(k) for every fixed C,
giving the stronger assertion for this case.

## 2. A budget for the union of repeated intervals

Now assume positive lower growth rate. Use d=β in general, or the
actual rate if it exists. For j≥1 let L_j be the longest word at j
that also starts somewhere earlier. It is finite and L_j ≤ βj+O(1)
by congruence and the forward bound. Fix τ>0. Mark the intervals

    [j,j+L_j)   for all j with L_j ≥ τj.

Let S(N) count positions of their union below N. We claim

    S(N) ≤ d N/(1+d) + o(N).                                     (3)

This uses arbitrary earlier partners, including starts close to
zero. Unlike [local repeats](local-repeats.md), it counts the full
matched spans of variable lengths and uses no clock cutoff.

Fix a small σ>0. Starts below σN cover O(σN)+O(1) places. Among
remaining intervals starting before N choose a minimal subcover
of their union **before truncation**. Every point belongs to at most
two selected intervals, since among three meeting intervals the two
outer ones cover the third. All lengths are ≥ τσN and all endpoints
are O(N). Thus the selection has bounded size for fixed τ,σ.
Trim overlaps to give disjoint target intervals inside [σN,N),
each still equal to an earlier translate of itself.

For a target with lag u, let v be the least multiple of u at least
ρN, where ρ>0 is small. Discard up to v−u initial letters. Chaining
equalities gives agreement with the translate by −v on the rest.
Cut into chunks of length ≤ v. Thus only boundedly many chunks
are needed and each source ends by its target start. The cost in
lost coverage is O_{τ,σ}(ρN).

Trace the copies back to the remaining positions F in [0,N).
Split at chunk boundaries whenever a source meets other targets
and recurse. The chunk index decreases at each recursion. Refine
F at all final source endpoints and at ceil(σN), then subdivide
the targets according to their source atoms. As in the copy lemma
of #170 this is a bounded partition. Every resulting word is an
atom of F or its copy. In particular copies from before ceil(σN)
need no special hypothesis on the heights of those earlier states.

Apply the distinct correction estimate to [ceil(σN),N) only. Its
floor is exponential in N by positive lower growth. The starting
log height is O(σN)+O(1). A word of length l has correction at most
3^l, so costs at most (1+d)l when d=β. For a limiting rate d use
the sharper bound (1+d)l+o(N): indeed each summand of the correction
has the form 2^j 3^a with a the ones strictly after position j of
the word. On every subinterval of length u,

    λ · (number of ones) = (1+d)u + o(N)

uniformly, by subtracting prefix estimates. This follows by logging
the step formula, since the total log correction on the whole escape
is bounded under exponential growth. The number of summands is ≤ N.

Charging each source atom once therefore gives

    (1−σ)N ≤ O(σN) + (1+d)|F| + o(N),
    |F| ≤ N − S(N) + O(σN) + O_{τ,σ}(ρN) + O(1).

Take N to infinity first, then ρ and finally σ to zero, proving (3).

## 3. Record lengths consume the budget at multiple scales

Write M(t) = max_{1≤j≤t} L_j and a = liminf M(t)/t. Suppose a>0
and fix 0<c<a and 0<τ<c. Put s = liminf S(t)/t. Since (3) leaves
infinitely many unmarked dates, one can approach s through unmarked
t: the ratio is nondecreasing across each run of marked positions,
and at its left boundary the preceding unmarked date changes the
ratio by o(1).

On this sequence of t there is j≤t with L_j≥ct. Its interval is
marked and ends by t. In particular j tends to infinity, and

    S(t) ≥ S(j) + L_j,
    S(j) + L_j ≤ d(j+L_j)/(1+d) + o(j).

So L_j/j ≤ d−(1+d)s+o(1), implying d−(1+d)s ≥ c and
s ≥ c + sc/(d−(1+d)s). Rearrange and maximize:

    c ≤ s(d−(1+d)s)/(d(1−s)) ≤ (√(1+d)−1)/(√(1+d)+1),

with maximum at s = 1−1/√(1+d). Let c increase to a. For
k=M(t)+1 the first second start exceeds t. Along a subsequence
realizing a this gives limsup r(k)/k ≥ 1+1/a, with infinity if
a=0 (M tends to infinity by pigeonhole). This proves (2).

## Arithmetic dependency and scope

The paper input [inequality (D)](../Shared/DistinctCorrections.md)
has a small-sum step flagged for verification upstream. Here is why
the standard theorems supply precisely the input used. In the proof
of #163 each fixed finite list of distinct shift monomials consists
of positive rational {2,3}-units of log height O(N), with no ratio
constant on an infinite subsequence by diagonal stabilization.
A fixed rational dependence recurring infinitely often would have a
fixed minimal vanishing subsum after restriction. Dividing by one
term yields a nondegenerate unit equation, so by
[Evertse, Schlickewei and Schmidt](https://arxiv.org/abs/math/0409604)
only finitely many ratio tuples occur. This contradicts stabilization.
For a nonzero fixed linear combination, discard zero coefficients.
Replace a largest monomial's coordinate at infinity by the combination
and keep coordinates at 2 and 3. Fix the maximizing index on a
subsequence. The product of norms is the absolute sum divided by
the largest monomial. If exponentially small, it remains so after
clearing to primitive integers by the product formula. Height is at
most exponential. The [Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)
would give a recurring dependence, impossible. A single term needs
no theorem. Thus the loss is at most 2^o(N) for each fixed box, as
required before choosing the scale in #163. The rest of (D) is
used as proved on paper there. Neither (D) nor the asymptotic
deductions here have been formalized in Lean.

The positive-integer mirror and fixed +5 maps have the same forward
exponent (use x+5 for +5) and parity congruence. For the mirror,
x_i ≤ 2x_(i+1) still holds on positive inputs. The absolute correction
estimate from #163 works for both, so there is no sign distinction.
On a fixed cycle r(k) ≤ k plus the period, and the escape hypotheses
fail. The outstanding question is how to exclude escapes whose first
repetitions are much later than these bounds.
