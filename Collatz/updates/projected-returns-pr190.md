> Original paper from [PR #190](https://github.com/AnarchoSystems/Collatz/pull/190). See the [edited research note](projected-returns.md) for the previously incorporated results. The additional paper arguments have not been independently certified.

# Projected returns and the additive energy of a Collatz segment

**Paper proof with [Lean arithmetic lemmas](../ReturnProjection.lean).**
Let B be the set of n consecutive distinct positive inputs of shortcut
Collatz. Count ordered quadruples in B with a+b=c+d by E(B). For
every fixed 0<γ<1/6 and all sufficiently large n,

    E(B) ≤ n³ exp(−(log log n)^γ).                                 (1)

Hence |B+B| ≥ n exp((log log n)^γ) by Cauchy. These bounds are
uniform over the starting integer, including prefixes of a possible
escape and least laps. The energy estimate also bounds the chance
that three independent uniform states from B satisfy a+b−c ∈ B.

More precisely, for a translated symmetric generalized arithmetic
progression P of rank r≥1 and parameter volume ≤ Cn, C≥1, we get

    |B ∩ P| ≥ δn  implies
    log n ≤ (K(r+1)^K / δ)^r log(2C/δ),          0<δ≤1,           (2)

with an absolute K. At fixed r,C this gives

    |B ∩ P| ≪_{r,C} n (log log n / log n)^(1/r).

The starting point is [Weaver, paper 31, §§8–9](https://rstation.ai/problems/collatz/papers/31),
which gives a negative power of log log log n for the normalized
energy. We use its return equations. The change is to project
perpendicular to the correction vector **before** taking binary
residues. This removes the determinant loss. The surviving points
lie on a single modular line, so in the thin case we can retain one
ordinary progression containing all those points. Dividing the density
among many lines would be expensive in the rank induction.

## 1. Short returns

Write P=b+v·z with z in a centered integer box of side lengths
L₁≥…≥L_r, volume W=∏ L_j ≤ Cn. Ignore trivial sides and handle
singletons directly. Say P is q-proper if the linear map is injective
on the box with radii multiplied by q. Use

    l=ceil(log₂(64C/δ)),    M=2^l,    g=ceil(16l/δ),
    q=12·3^(3g).

Suppose ≥δn states are selected from P. Chain consecutive selected
dates when their time gap is at most g. There are at most 1+n/g
chains. A good point has at least l further edges in its chain.
Assume n≥16M/δ, as otherwise (2) already holds. There are at least
3δn/4 good points since at most l(1+n/g) fail.

For an edge w from x to y taking t steps with a odd steps, put

    d_w=2^t,    m_w=3^a,    D_w=d_w−m_w,    B_w=d_w y−m_w x.

Here D_w is odd and |B_w|,|D_w|≤3^g by affine iteration. Write
z(x) for the coordinates when P is q-proper, and set

    e_w=d_w z(y)−m_w z(x),     v·e_w=B_w−D_w b.

When all pairs (D_w,B_w) are proportional, choose any anchor u.
Then D_u e_w=D_w e_u. Indeed the scalar equality on the endpoints
is balanced (the sum of coefficients is zero), and the positive
and negative coefficient masses are each ≤ q. Thus q-properness
lifts it to coordinates. This works even for an ordinary progression
with nonzero step just by cancellation. In particular for the first
coordinate f=z₁, the integer h(x)=D_u f(x)−(e_u)₁ satisfies

    d_w h(y)=m_w h(x).                                           (3)

Hence 2^l divides h(x) at every good point, by iterating (3).
Since D_u is odd all good first coordinates agree modulo M. If
L₁≥M this gives at most 2W/M good points. If L₁<M, apply the
same argument to every coordinate, giving just one point. Both
contradict the count of good points.

## 2. Rank one

For an ordinary progression of length ≤ Cn and positive step v₁,
the preceding argument forces independent anchor pairs u,w. Then

    0 ≠ Δ = D_u B_w−D_w B_u,     v₁ divides Δ,     |Δ|≤2·3^(2g).

All selected points thus lie in an interval of O(Cn·3^(2g))
integers. For completeness an interval of length H contains O(H^0.98)
states from any distinct segment. Take k=ceil(log₂ H). Apart from
the last k dates, send each visit forward k steps. Words with more
than 0.6k ones account for ≤2^(H₂(0.6)k) visits since each word
fixes one residue modulo 2^k. For each lower count a the endpoints
lie in an interval of length ≤3^a+(3/2)^k by affine iteration.
They are distinct. Sum over a and use H₂(0.6)<0.971 and
0.6 log₂ 3<0.951. This elementary weaker version of the
[interval bound](https://github.com/AnarchoSystems/Collatz/pull/189)
suffices here.

Consequently δn ≪ (Cn·3^(2g))^0.98, giving (2) at rank one.
No properness assumption is needed in this case.

## 3. One modular line

Suppose now that P is q-proper and we have independent anchors u,w.
Define vectors A=B_w e_u−B_u e_w and F=D_u e_w−D_w e_u. Then

    Δ e_i=D_i A+B_i F                 for every short edge i.    (4)

Indeed the identity holds for both scalar components D and B in
place of e by expansion. Hence the endpoint relation is balanced
and true, and has total absolute coefficient mass at most
3·(2·3^(2g))·(2·3^g)=q, so it lifts. Also v·F=Δ, so F≠0.

For **each** integral linear functional p with p(F)=0 apply p to
(4) for i and u and cancel Δ over the integers. This gives
D_u p(e_i)=D_i p(e_u). Therefore (3) holds with
h(x)=D_u p(z(x))−p(e_u). The lemmas cancelAnchor and sameResidue
in the linked module verify this cancellation and the common
congruence for two chains under the projected identities. The lift
and counting arguments are on paper.

Let f be F divided by the gcd of its entries, and choose an odd
entry f_j. For any two good points the difference z of their
coordinates satisfies f_j z_k−f_k z_j ≡ 0 mod M for every k, by
using precisely these functionals. Thus all good points lie on one
translate of the line generated by f modulo M.

If L₁<M there are at most M such points. Otherwise, if f₁ is even,
fix all coordinates except the first. The odd pivot j fixes the first
residue, giving at most 2W/M points. Thus f₁ is odd. Each remaining
coordinate k has the form

    z_k ≡ a_k + b_k z₁  mod M

on the good set. We claim every such coordinate is **constant over
the integers**. If L_k≥M, fixing all other coordinates leaves at
most 2L_k/M choices, impossible. Suppose L_k<M and two distinct
values occur. Write d=gcd(b_k,M). Necessarily d<L_k. As z₁ runs
through a full period of length M, there are at most L_k/d+1
admissible residues for z_k, each with d preimages. Each residue
gives at most one actual value. Thus there are at most

    ceil(L₁/M) · 2L_k ≤ 4L₁ L_k/M

pairs. Multiplying by the other side lengths contradicts the good
count. This proves the claim. The good points lie in a single
ordinary progression of length L₁≤Cn. Apply §2 to that progression
with density δ/2 on the original timeline.

## 4. Removing properness

If the q-dilated box is nonproper, apply
[Tao and Vu, Theorem 1.9](https://arxiv.org/pdf/math/0701005#page=3)
at properness parameter one to its untranslated progression. The
rank drops by at least one, and restoring the translation gives a
container with volume ≤ C'n where

    C'=2^r r^(6r²) q^r C.

The new progression is proper, so its image size equals the volume.
Round radii down to integers. Keep the same δ and n. Since
log(2C'/δ) ≤ K₀(r+1)^3 δ^(−1) log(2C/δ), iteration at most
r−1 times followed by the proper case proves (2), enlarging K
to include the rank-one estimate and small-n alternatives.
For fixed rank, substitution of a sufficiently large constant times
(log log n / log n)^(1/r) for δ gives the displayed intersection bound.

## 5. Energy

Suppose E(B)≥εn³, 0<ε<1/2. By
[Tao, Theorem 5.4](https://arxiv.org/pdf/math/0601431#page=17)
in the discrete integers, a translate of a finite approximate group
H of size ≤ ε^(−O(1))n and doubling ≤ ε^(−O(1)) contains at least
ε^O(1)n members of B. Put L=log(2/ε). By
[Sanders, Theorem 1.4](https://arxiv.org/pdf/1212.0458#page=4),
H is covered by exp(D) translates of a centered convex progression
of dimension ≤D and size ≤exp(D)|H|, with D=O_η(L^(3+η))
for every η>0. The finite subgroup in the coset formulation is
trivial in the integers.

Here are details on the volume when the linear image is noninjective.
Apply [discrete John, Tao and Vu, Theorem 1.6](https://arxiv.org/pdf/math/0701005#page=3)
to the lattice points of the defining convex body in their span.
This puts them between a symmetric box progression and its dilation
by exp(O(D log(2D))). Project both to the integers. The larger image
is covered by exp(O(D² log(2D))) translates of the smaller by tiling
the parameter box (with integer radii, or rounding up the covering
factor). The smaller image lies in the convex progression. Applying
Theorem 1.9 at parameter one to the larger image now gives an ordinary
proper generalized progression with log volume at most
log |H| + O(D² log(2D)). For fractional radii, an interval of radius
tR is coverable by O(t) translates of one of radius R on the lattice,
including when R<1.

One translate therefore supplies (2) with r≤D (allow rank one for a
singleton), log(1/δ)=O(D), log C=O(D² log(2D)). Taking logs in (2)
gives log log n ≪ D². For any fixed γ<1/6 choose η>0 with
γ(6+2η)<1. Substitution of ε=exp(−(log log n)^γ) contradicts
this bound for large n, proving (1).

**Limits.** The same estimates work for the mirror and +5 along
positive paths, since the correction in §1 changes by a fixed
factor, absorbed by increasing q and the constants. These bounds
exclude additive concentration. They neither force such concentration
nor provide descent or a test of the sign.
