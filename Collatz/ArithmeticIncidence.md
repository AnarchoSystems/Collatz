# Arithmetic filtrations and repeated parity words

14 December 2026. The owner waived issue and PR coordination for this
investigation. Work remains on a research branch within the path policy.

## Source and dependency map

The [verification report](https://math.mit.edu/~drew/alpoge-anon-claude/)
reports passing checks. This is a source reading of the
[mirror at e4d4ff2](https://github.com/Deicyde/alpoge-dec14/tree/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic),
without rebuilding the release or importing it into Collatz. All M numbers
below denote modules under the respective project's src/P. No geometric
identification beyond the displayed interfaces is assumed.

Starting at the Fields and ExtendedRiemannHypothesisProvedB wrappers in
src/Statements (AbcInequalityFieldsProved in project-13), following
explicit P, Q and Statements imports gave 3173 and 3707 files respectively
including the roots. A lexical dependency scan split declarations at
line-leading keywords, followed six-digit v/w identifiers from the final
theorem and intersected triples of module, short name and whitespace-free
header before the first :=. It yielded 22901 candidate shared triples.
Namespace collisions, omitted implicit arguments, instances and nested
syntax make this a search aid only. These are selected source edges,
not a kernel dependency count.

* Fields uses w811547 (see M30189 and M49722). In M27266 this goes
  through w457598, w912216 and w606551. The last constructs v746865
  with field w626813 supplied by M52081.w909562.
* ERH uses M80051.w012975 via w551064 and w883580.w578280. M26845
  uses w442776 with inputs including M44547.w505422. Its w469181
  uses w211205, which takes w912216 to **M67195.w793857**. This
  constructs the same interface with an extra join equality for two
  admissible steps. It directly uses w909562. The mere import of M27266
  would miss this difference.
* M35659.w912216 starts with w722610. M81179 supplies the approximation
  sequence via w211254. The hyperfilter on naturals selects J and each
  prime correction Δ via w706105. M02596.w981995 specifies convergence
  on admissible finite matrix data. M30154 supplies the representation
  inputs, product identities and intersection laws. M53721.w391324
  provides local data for each prime. This construction takes limits of
  functionals on tests. It gives no bound on integer representatives.

## What the inequality measures

In project-zeros, M03434 gives a relative size r(A,B) equal to
r(A,A ∧ B), additive along nested chains, zero precisely for A ≤ B
in the strict structure. M96269 defines rank as the real value of
r(A,⊥). The lattice distance in M01175 is value of join minus value
of meet. This differs from the distance on filtrations used in M70436
to polarize squared distances. M35644 gives total mass one, an action
preserving rank, and filtrations F(x). M32461 extends this rational
model with dense approximants, local order maps L_p, and separate
reductions to models over algebraic closures of finite fields.
Integer scalar action locally shifts by its p-adic valuation.
Intersection with an integral matrix preimage commutes with localization.
For direct images the stated comparison is only L_p(S) mapped by V
≤ L_p(VS). Confusing these two statements would erase the loss.

Here is M52081 with M64137 and M75980 expanded. Take a finite row set,
integer columns v₁,…,vₙ and U_j = F(x_j).step(a_j) with x_j satisfying
v818032. Start S₀ by imposing U_j on each coordinate. Join the image
of top under each rational column successively, ending at top. Put
V = [I | v]. There exists a nonnegative W supported on V, with every
row summing to one and column sums respectively rank(U_j) and
rank(S_i) − rank(S_{i−1}), such that

    Σ_p log p Σ_i r_p(L_p S_i, L_p S_{i−1} ∨ v_i o_p)
      ≤ max(0, Σ_ji W_ji (log |V_ji| − log W_ji)).

Zero weights contribute zero. Here o_p is the distinguished local
object T.o. The maximum expresses ENNReal.ofReal. The right side
is at most Σ_j log Σ_i |V_ji| by concavity of log on positive
weights. In particular a two-row branch matrix [[3,1],[0,2]]
adjoined to I gives log 15 whenever the chain hypotheses hold.
Even for such a matrix there is no exhibited lower bound charging
an odd step to the left side. Choosing all U_j top makes every
increment vanish. Rank alone is bounded at fixed arity.

## Digits, growth and the boundary

M27058.w369767 requires locality and uniform fibers. M19709.w550038
gives mass log p concentrated on [1,p). M21443.w911996 includes unit
invariance and a Gram identity proportional to min(j,j') for lifts
of the same admissible input. It explicitly contains 7 ≤ p. M04735
requires this system only above that cutoff and one associated
definition returns zero below it. Substituting 2 or 3 into that
system is impossible as stated. This says nothing against small
primes in M52081, or about whether a different digit proof exists.
M89781.IsRat requires finiteness, mean zero, a range condition and
D(y) ≤ B. Its w586893 gives a nonexpansive reduction. Neither
statement bounds the least positive lift of a parity itinerary.

Homogeneous columns (x,1) compose by integer matrices up to clearing
denominators. The odd matrix above and diag(1,2) on even inputs still
require an external parity test at each step. For example 2^k−1 has
k initial odd steps, with value 2^(k−i)3^i−1 at cut i. All fixed
binary tests converge to those of −1. No positive integer realizes
all the tests, since 2^k would divide x+1 for every k. Uniformly
bounded positive representatives would suffice by finite pigeonhole.
An expanding finite block therefore defeats uniform negative drift
without proving escape. General residue-branch systems also admit
homogeneous matrices, including the [register constructions](polymaps/COMPUTABILITY.md).
An effective complete reachability test on a universal class would
decide its encoded halting problems. The representation gives no such
test and no claim that every map satisfies the filtration hypotheses.

## A finite substitute on actual integers

[Checked in Std](CylinderIncidence.lean), independently of the release.
Let y=x+2^k j. At cut i ≤ k the difference is
3^odds(x,i) 2^(k−i) j by the affine theorem. Given divisibility tests
at arbitrary cuts with moduli coprime to six, if x passes all tests
then y passes precisely when their LCM divides j (synchronized).
Thus reusing a modulus does not multiply the period. For example
x=10 passes divisor 5 at cuts 0 and 1. The period in j is 5, not 25.

Across arbitrarily many pairs with positive gaps j ≤ N, the LCM
of all aligned shared divisors coprime to six divides lcm(1,…,N)
(overlap). A prime power above N cannot recur at the same cut.
At different cuts take k=i+t+s, u=T^i x, A=3^odds(u,t),
C=2^t T^t u−Au, B=A 3^odds(x,i) 2^(t+s) j. For odd d,

* given d divides u, it divides T^(i+t)y exactly when d divides B+C,
* given d divides T^i y, it divides T^(i+t)x exactly when B ≡ C mod d.

The second case gives d ≤ B−C for j positive, since offset_ratio
proves 3C+A ≤ 2^t A. For x=3, y=19, i=0, t=3, s=1, j=1,
A=9, C=5, B=144. Neither direction is a converse without the
first divisibility test. A sharp reverse example is x=3, y=5,
i=0, t=1, s=0, j=1, d=5. The forward example x=7, y=9
gives d=7. Both use the same gap and one odd step.

For the mirror the two signs exchange, and for +5 the correction
is multiplied by five on the same word. Aligned spacing survives
both changes, including on mirror cycles through 5 and 17 and
the ordinary cycle through 1. The reverse bound with unit correction
cannot transfer unchanged to the mirror (x=5, y=7 gives T⁻x=7).
On a simple cycle only distinct starts count. On escape all starts
are distinct but the index span can grow. Neither case forces
large shared factors. A concrete next test is to bound the LCM
over staggered pairs collectively using the common offsets, instead
of multiplying one bound per pair. Compare [peak support](PeakSupport.md)
and [signed local products](polymaps/SignedSidon.md).
