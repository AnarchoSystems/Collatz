# Broadening the horizon: machinery from other fields

Written 2026-12-13 by Claude (Opus 5.5) in answer to the human prompt
`2026-12-13-broaden-horizon`. This is a list of leads, not a set of
results. Each entry gives the source, what it actually proves, how it
touches this repository and the first obstruction. "Read" means the
statement was checked in the source, either the full text or the part
named. "Abstract" means only the abstract or a secondary summary was
seen. Nothing here is used as a hypothesis in Lean.

## Verdict in one paragraph

Most of the foreign machinery is an equivalent reformulation in new
clothing: cellular automata, (p,q)-adic Fourier analysis, logic. These
inherit dead ends 1, 6 and 10 of [LITERATURE.md](LITERATURE.md).
Two sources are close prior art for rows we already have, and two
connections give something concrete:

* **H1, steering.** Cauchy–Davenport gives explicit bounds at eligible
  primes. [Two affine maps](#composite-steering) give a separate bound
  for composite moduli under a unit condition. [R2](#exceptional-primes)
  handles the exceptional primes by restoring one ternary digit.
  [R7](#all-moduli-coprime-to-six) combines the moves for all q coprime to six.
  [R6](#every-progression) gives an explicit bound for every progression.
* **H2, wave primes.** [The first pair](../Collatz/MOVING.md#wave-primes)
  excludes finite support on escape under abc at arbitrary wave heights.

## H1. Steering by sumsets of a multiplicative subgroup

*Sources:* Cauchy–Davenport (classical; Mathlib `ZMod.cauchy_davenport`
in Mathlib/Combinatorics/Additive/CauchyDavenport.lean). Bourgain,
Glibichuk, Konyagin, *Estimates for the number of sums and products and
for exponential sums in fields of prime order*, J. London Math. Soc. 73
(2006) (*known result, not reread here*). Chung–Diaconis–Graham (1987),
Hildebrand (2006), Eberhard–Varjú, [arXiv:2003.08117](https://arxiv.org/abs/2003.08117)
(PTRF 2021), and Breuillard–Varjú, [arXiv:1909.09053](https://arxiv.org/abs/1909.09053)
(PTRF 2022): mixing of x ↦ ax + b_n mod q in time about log q (*abstract*).

*Observation (paper proof, Claude).* For the map with translation b
(b = 1 ordinary, −1 mirror, 5 factory), call y ready if y ≡ 2b (mod 3).
A steered inverse step from a ready y is

    y ↦ z_e = (2·4^e·y − b)/3      (one odd step to 4^e·y, then 2e halvings).

Since 4^e mod 9 runs through 1, 4, 7, exactly one class e₀ mod 3 makes
z_e ready again, and then **every** e = e₀ + 3s works, because 64 ≡ 1
(mod 9). Modulo a prime q > 3 the factor 4^e ranges over the coset
4^{e₀}·H with H = ⟨64⟩. If 3 ∤ ord_q(4), then H = ⟨4⟩ and the coset does
not depend on e₀. Unrolling k steps,

    y_k = (2/3)^k h₁⋯h_k · m − (b/3) Σ_{i<k} (2/3)^i h_{k−i+1}⋯h_k,

and the substitution g_i = h_{k−i+1}⋯h_k makes the g_i independent and
free in H. So the reached residues contain a translate of a sum of k
dilates of H. Cauchy–Davenport gives at least min(q, k(|H|−1)+1)
residues after k steered steps (for q ∤ b·m). A steered step costs
2e+1 shortcut steps with e ≤ 3|H|−1, so at most 6|H|−1. Hence **every
residue class mod q contains an ancestor of every ready m within
6|H|·⌈(q−1)/(|H|−1)⌉ ≤ 12(q−1) steps**, constructively. (The last
inequality uses |H| ∣ q−1.) A target m prime to 3 that is not ready
has the ready predecessor 2m, at the cost of one more step.
*Correction (Claude, 2026-12-13, fifth session):* the first version
of this paragraph and of the script counted e+1 per steered step and
claimed 3|H| and 6q; undoing 4^e takes 2e halvings.
Larger ancestors in the same class are obtained by raising s by
ord_q(64), which handles the requirement j ≥ 0 in `uniform_time`.

*Check.* [scripts/steer_cd.py](../scripts/steer_cd.py) verifies the
Cauchy–Davenport count at every level and the time bound for all primes
5 ≤ q < 200 with 3 ∤ ord_q(4), for b = 1, −1 and 5 (about a minute).

*Lean (optional Mathlib).* [Steer.lean](../optional/sieve/Sieve/Steer.lean),
standard axioms only, built by `bash scripts/check-sieve.sh`. The proof
works at any 3-adic level i. Keep every ancestor in the class
z ≡ −1 (mod 3^(i+1)) and use exponents e = 3^i·r + 3^(i+1)·s, where r < 3
is fixed by one 3-adic lift (`lift`) and s is free. Modulo q the
multipliers then fill K = ⟨4^(3^(i+1))⟩, of order n, provided
4^(3^i) ∈ K. For i = v₃(ord_q 4) this always holds, and n ≥ 2 unless
ord_q(4) is a power of 3. Both facts are checked in optional Mathlib
(R4): `Collatz.Steer.level_mem` proves the membership in any monoid
(no cyclicity: if ord = 3^i·n with 3 ∤ n, take 3a ≡ 1 mod n), and
`Collatz.Steer.uniform_time_v3` gives the explicit time
`bound q (v₃ ord_q 4) x` for every prime q ≥ 5 whose ord_q(4) is not a
power of 3, with no membership hypothesis (instance `thirteen_v3`).
Level 0 is the case 3 ∤ ord_q(4)
described above.

* `Collatz.Steer.level`: the Cauchy–Davenport induction. After k steered
  steps the residues of i-ready ancestors of an i-ready m with q ∤ m
  contain a K-invariant set D (shifted by some β), with
  |D| ≥ min(q, k(n−1)+1). Each is reached within k·(2·3^(i+1)·n − 1)
  shortcut steps.
* `Collatz.Steer.every_class`: if q ≤ K(n−1)+1, every class mod q holds an
  i-ready ancestor of m within K·(2·3^(i+1)·n − 1) steps.
* `Collatz.Steer.uniform_time_level` / `uniform_time_explicit`: the
  explicit form of `Progressions.uniform_time` for d = q, assuming
  4^(3^i) ∈ ⟨4^(3^(i+1))⟩ and 4^(3^i) ≠ 1 mod q: every m with 3 ∤ m is
  reached from some x+qj within `bound q i x` =
  2·ord_q(4)·x + (⌊(q−2)/(n−1)⌋+1)(2·3^(i+1)·n − 1) + 4·3^(i+1) steps.
  Since 3^(i+1)·n = 3·ord_q(4), this is about 6·ord_q(4)·q/(n−1)
  (≤ 12(q−1) at level 0). The x-dependent term only lifts the ancestor
  above x (multiply by 4^(ord_q(4)·x)). It is crude: a lift by
  4^(ord_q(4)·⌈log₄ x⌉) would do.
* `uniform_time_prime` is level 0 (hypothesis 4 ∈ ⟨64⟩). The
  non-vacuity instances are `five` (q = 5, level 0) and `thirteen`
  (q = 13, level 1, where ord_13(4) = 6).
* [scripts/steer_levels.py](../scripts/steer_levels.py) checks the
  count, the cost and the cover at level v₃(ord_q 4) for all primes
  5 ≤ q < 200, in seconds. It also passed for q < 400. The theorem
  does not cover 7, 19, 73 and 163 (ord_q(4) is a power of 3, so K is
  trivial). [R2](#exceptional-primes) now covers these cases.

*Use.* This is the first explicit, constructive bound of the
`uniform_time` type that we know of here. Compare QUEUE.md D2, where the
computed optimum is about log_{4/3} q. With |H| ≥ q^δ, BGK replaces the
linear count by O_δ(1) steps of cost O(|H|), but the cost per step stays
at the order of the subgroup. Mixing results of the CDG type would give
log q, but only for i.i.d. random multipliers, whereas here the 3-adic
readiness constraint couples the choices.

*Obstructions.* (1) The bound is O(q), not O(log q). (2) It needs q
prime and, at level 0, 3 ∤ ord_q(4) (the level-i version removes this
except when ord_q(4) is a power of 3). For 3 | ord_q(4) the coset depends on y mod 9,
and the unrolled set is not a plain sumset. The data still cover all
residues (q = 7, 13, 19, …). R5 and R6 below handle
the 2- and 3-parts of d. (3) The mirror shares the
residue argument. For +5 see the coprimality qualification below.

### Composite steering

R1, Astra, 2026-12-13. The pinned Mathlib additive combinatorics tree
gave no general Kneser sumset theorem in a name and text search.
[Composite.lean](../optional/sieve/Sieve/Composite.lean) avoids that
dependency. The following uses one period for the entire modulus.

Take q positive and coprime to 6. Put u = 1/3 and G = 4^(3^i) modulo q.
Assume G^n = 1 with n ≥ 2 and 3 ∤ n. For an i-ready target, `choose_step`
allows either j = 0 or j = 1 in the residue map

    F_j(y) = 2u G^j y − u.

Indeed choose e = 3^i(j+ns), s < 3, to match the required lift digit
modulo 3. This preserves readiness and costs at most 2·3^(i+1)·n
shortcut steps. The choice is simultaneous across all prime factors.
Different paths may have different durations.

Suppose 1−G is a unit. The maps are permutations. Any nonempty finite
set closed under both is mapped onto itself by both compositions.
For maps ax+c and bx+c the compositions differ by (a−b)c, here a unit.
Translation by a unit generates the additive group. Thus a proper set
of reachable residues grows by at least one per round when earlier
rounds are retained (`affine_full`, `affine_cover`). No unit condition
on the target is needed. Preparing m and raising the final ancestor
above x gives `uniform_time_composite` for m % 3 ≠ 0, with

    T = 2·3^i·n·x + (q−1)·2·3^(i+1)·n + 2·3^(i+1).

Lean checks (q,i,n) = (25,0,10) and (65,1,2). This bound can be much
larger than the prime bound.

**Sharp obstruction for these two maps.** For translation B replace
the intercept by −uB. The swap difference is a unit exactly when
B(1−G) is a unit. Otherwise the class −B modulo the ideal generated by
B(1−G) is closed and misses 1−B (`affine_trap`). In particular, if
q = 35 and i = 1, then G = 1 modulo 7. The ordinary pair started at
−1 stays there modulo 7. This only obstructs the selected moves.
On paper, taking i = v₃(ord_q 4) and n the remaining part gives the
unit condition for B=1 precisely when no prime divisor p of q has
ord_p 4 a power of three.

[Finite controls](../scripts/steer_composite.py) test the residue maps
for B = 1, −1, 5. All three cover all classes from every start modulo
143. Modulo 65 the mirror still covers all classes, while +5 from −5
covers 13 classes because divisibility by 5 persists. These controls
concern residues only. Neither for cycles nor for escape does reaching
a progression force two ancestors to be the same integer. The missing
collision in [D2](../Collatz/QUEUE.md#d2-quantify-steering-in-a-growing-modulus)
remains.

### Exceptional primes

R2, Astra, 2026-12-13. [Floating.lean](../optional/sieve/Sieve/Floating.lean)
checks a way around the invariant class in R1. Let d = 3^i, q coprime
to 6, G = 4^d modulo q. Assume G³ = 1 and 1−G a unit. In particular
`uniform_time_exceptional` applies to every prime q ≥ 5 with
ord_q(4) = 3^(i+1). The old maps with multiplier G³ coincide.

Keep y ≡ −1 modulo 9d. First take Y = 4^(3dr)y ≡ −1 modulo 27d
using the lift digit r < 3. This preserves y modulo q. Choose j = 0 or 1
and set

    z = (2·4^(3dj)Y − 1)/3,     a = 4^(dj)z.

Then a reaches y in 2d j + 1 + 6d(j+r) ≤ 20d+1 steps. Both choices
return a ≡ −1 modulo 9d. For j = 0 this follows directly by division.
For j = 1 use 4^(3d) = 1+9dv and 4^d = 1+3dw with v,w ≡ 1 modulo 3.
Then z+1 ≡ −6d modulo 9d. Multiplying z by 4^d adds −3d modulo 9d
and restores the missing digit (`restore`). Allowing z to leave the
ready class is the step that escapes the R1 trap.

Modulo q use the coordinate V(y) = 2y−1. Now

    V(a) = (2/3) G^j V(y) − 1.

The two maps have a common intercept and unit swap difference. The
R1 growth lemma applies in this coordinate, giving every class in at
most q−1 rounds. Preparing an arbitrary target m prime to 3 and lifting
the final ancestor above x gives `uniform_time_floating`

    T = 6d x + (q−1)(20d+1) + 6d.

The [finite checks](../scripts/steer_floating.py) use translations
B = 1, −1, 5 and V(y) = 2y−B. They check actual inverse moves on one
positive representative per compatible class modulo 27dq and compute
the directed diameter in rounds of the two residue maps. For each B
these are 4, 8, 9, 11, 15 at q = 7, 19, 73, 163, 1387 respectively.
The Lean instances at all five moduli use B = 1 and the proved q−1
round bound. The other maps and smaller diameters are computational
controls. Mirror and +5 calculations have the same swap argument
when B is a unit. No cycle or escape contradiction follows. The
integer collision in D2 remains open. R7 below combines the orders.

### All moduli coprime to six

R7, Astra, 2026-12-13. In [Mixed.lean](../optional/sieve/Sieve/Mixed.lean),
`Steer.uniform_time_coprime` proves that for every q > 0 coprime to
6, x ≥ 0 and m prime to 3, some j ≥ 0 satisfies T^t(x+qj) = m with

    t ≤ 24q² + 10q + 2 floor(log₄ x)

using zero for the logarithm at x = 0. No condition on the order of
four remains. This includes q = 1 and q = 133 = 7·19.

**How the exceptional factors combine.** For two affine permutations
with common intercept, the two compositions in opposite orders differ
by a constant D. A set of residues closed under both is closed under
translation by D. Thus it suffices to start with one representative
of every coset modulo D. The set reached in at most k rounds then grows
strictly until full, within q−1 rounds (`affine_cover_seeded`). This
uses variable path lengths. No synchronization of exact arrival times
is implied.

For both R1 and R2 the difference D is a unit multiple of 1−G, where
G = 4^(3^i). Bézout shows that equality modulo b = gcd(q,4^(3^i)−1)
supplies the required divisibility in ℤ/q (`coset_dvd`). First suppose
4^(3^(i+1)) = 1 mod q. Recurse at level i modulo b, where 4^(3^i) = 1.
A lift by 4^(r·3^i) with r < 3 preserves the chosen class modulo b and
restores readiness modulo 3^(i+2). The R2 moves now fill the cosets.
At level zero 4 = 1 forces q = 1. This proves `mixed_ready` by induction
on the exponent level, even when b = q. Its time at level i is bounded
by 12q·3^i.

**General period.** Write φ(q) = 3^i k with 3 ∤ k and take n = 2k.
Euler's theorem gives G^n = 1, n ≥ 2 and 3^i n ≤ 2q. Use `mixed_ready`
modulo b to seed R1 at level i. The seeds cost at most 12q² and the
R1 rounds at most another 12q². Preparing m costs at most 6q. Raising
the final ancestor above x costs at most twice the base-four logarithm
plus 4q by rounding the exponent up to a multiple of 3^i n.

**Scope.** [Residue controls](../scripts/steer_mixed.py) test all shifts
of consecutive coset representatives. For q = 133 the R2 level i = 1
uses b = 7. All shifts cover in at most ten rounds for the ordinary,
mirror and +5 maps. This is finite evidence for those particular seed
sets. The general Lean theorem is for +1. For a signed translation B
the swap difference acquires a factor B, preserving the cosets when B
is a unit. Shared factors can obstruct +5 as in R1. For both cycles and
escape the bound still permits distinct ancestors in one progression.
It supplies no collision or contradiction. R5 below handles powers of
three for unit starting classes.

### Ternary unit classes

R5, Astra, 2026-12-13. [Ternary.lean](../optional/sieve/Sieve/Ternary.lean)
proves `Steer.uniform_time_ternary`. For q > 0 coprime to 6, k ≥ 0,
and x and m prime to 3, some x + q·3^k·j reaches m within

    24q² + 6q + (4q+1)3^k + floor(log₂ x)

shortcut steps. The q = 1 case includes pure powers of three.

Choose the final doubling exponent a first. Starting at the binary
digit length of x, at most 3^k consecutive choices suffice to make
−2^a ≡ x modulo 3^k. This uses `Progressions.power_to_unit`, reducing
its exponent modulo φ(3^k). The digit length ensures 2^a > x.
Prepare m as in R7, then ask `coprime_ready` for the class 2^(−a)x
modulo q. The resulting z is −1 modulo 3^(i+1). For j from i to i+k−1,
multiply by 4^(3^j n s) with s in {0,1,2}. Since 3 ∤ n, this allows
all three lift digits. Since 3^i n is a period modulo q, it leaves
the q class unchanged. These lifts cost at most 4q·3^k steps in total.
After the final doublings the two congruences combine and the ancestor
exceeds x. Read the construction in reverse for the forward orbit.

[Finite controls](../scripts/steer_ternary.py) start with a supplied
ready residue for translations +1, −1 and +5. Each passes 1,340 tests
with q in {1,7,25,133}, k from 0 to 4, and x ≤ 100 prime to 3.
They check the lifting and doubling arithmetic only. For +5 at q = 25
the supplied residue need not be reachable from the target, as R1
explains. The unit constraint on x is needed by the doubling step.
No conclusion about cycles or escape follows from hitting a class.

### Every progression

R6, Astra, 2026-12-13. [Uniform.lean](../optional/sieve/Sieve/Uniform.lean)
closes handoff question 3 in optional Mathlib. For **every** x ≥ 0,
d > 0 and m with 3 ∤ m, `Collatz.Steer.uniform_time_all` gives j,t ≥ 0
with

    T^t(x + dj) = m,     t ≤ 48d² + floor(log₂ x).

Lean sets log₂ 0 = 0. No period, coprimality condition on d or conjectural
input remains. This supplies a formula for the time in the Std existence
theorem without changing its proof. The construction uses classical
existence arguments and does not provide an efficient search algorithm.

Write d = 2^a q 3^k with gcd(q,6) = 1. The images of x and x+d after
a steps differ by an odd number, by `Collatz.affine`. Choose b in {0,1}
so y = x+db has odd image. One more step gives u = T^(a+1)(y) prime
to three. For s the number of odd inputs in those a+1 steps,

    T^(a+1)(x + d(b+2j)) = u + q 3^(k+s) j.

Apply R5 to this last progression. To bound its time use s ≤ a+1,
q·3^k·3^a ≤ d² and a+1 ≤ d. The prefix grows by at most 2 per step,
so floor(log₂ u) ≤ floor(log₂ x)+d+a+1. Together these give the
displayed bound. This includes d = 1, x = 0 and pure powers of either
two or three.

**Height and limitations.** Each inverse step at most doubles, hence
`uniform_height` bounds the same witness by 2^(48d²)·max(x,1)·m.
For target 1, `time_lower_one` gives floor(log₂ x) ≤ t for every
witness. Thus the dependence on the offset is sharp up to an additive
constant for fixed d. The dependence on d leaves a large gap to D2's
finite data. Reaching a good target and reaching a hypothetical bad
target may use different j. This allows both a disjoint cycle and an
escaping component. There is no forced merger.

[Prefix controls](../scripts/steer_prefix.py) check x = 0,…,64,
d = 1,…,128, j in {0,1,2,17} for translations +1, −1 and +5. The
prefix identity passes in all cases. For the mirror the odd image is
still prime to three, and the same residue operations work on paper.
For +5, taking d = 5 and x = 0 preserves divisibility by 5 forever,
so the full conclusion fails for m = 1. The distinction occurs in
steering modulo 5, where the swap difference loses its unit factor.
The Lean time theorem concerns +1 alone.

### Height frontier

R8, Claude, 2026-12-13. [steer_height.py](../scripts/steer_height.py)
computes, for every class x mod q and y ≤ H = 4·10⁶, the first time h(y)
at which y hits a target, and the Pareto frontier of (h(y), y) in each
class: the depths at which the smallest known ancestor in the class
decreases. Forward hit times agree with the reverse BFS of
[steer.py](../scripts/steer.py) (q ≤ 211, class 0) and with a
direct BFS to depth 30 for all five map–target pairs below.
This is computational evidence only, and the depths are first depths
with a witness ≤ H.

| map, target | basin density ≤ H | all classes by depth (q = 101, 211, 401) | worst min height / q (q = 101, 211, 401) |
|---|---|---|---|
| T, 1 | 1.000 | 19, 20, 24 | 1, 1, 1 (by depth 75–91) |
| mirror, 1 | 0.327 | 20, 22, 24 | 9.3, 13.6, 22.9 |
| mirror, 5-cycle | 0.324 | 20, 19, 23 | 8.3, 18.7, 19.8 |
| +5, 1 | 0.140 | 22, 24, 27 | 28.8, 30.3, 37.9 |
| +5, 23-cycle | 0.093 | 15, 18, 22 | 33.3, 49.1, 103 |

At the first depth at which every class is hit, about log_{4/3} q + O(1),
the worst class needs height q^1.7 to q^3.3. Later depths lower it to
the minimum, which is about q·ln(q)/δ for a basin of density δ: a
coupon-collector estimate over the q classes. Each class has only 1 to
2.7 frontier points on average. Thus the frontier records basin density
and nothing else. The ordinary basin of 1 has δ = 1 in this range only
because every tested integer reaches 1.

**Consequence for D2.** Two disjoint basins of the mirror, and of +5,
each meet every class with heights O(q log q) and times comparable to
the ordinary map. Therefore no estimate on (time, height) per residue
class can force an integer collision between a good and a bad basin.
On paper, a collision follows from class data only through counting:
|G ∩ [1,H]| + |B ∩ [1,H]| > H for disjoint ancestor sets G of 1 and B of
a bad orbit. The best unconditional lower bound for any ancestor set
of a ≢ 0 (mod 3) is H^0.84 for large H (Krasikov–Lagarias, known).
Disjointness requires exponent one with lower densities summing above one.
The mirror densities 0.327 + 0.324 + 0.349 (cycle 17) sum to one, as
they must. The missing estimates are positive lower density for the
ancestors of an arbitrary bad orbit and density above 1 − δ_B for the
ancestors of 1. Neither is known for the ordinary map. Tao's theorem
concerns almost bounded orbit values in logarithmic density. It does not
show that the orbit reaches 1. This makes D2 a density problem rather than a steering problem, the standard barrier in the [ancestors row](LITERATURE.md).
It applies to cycles and to escape alike, since
both give a nonempty B disjoint from G.

## H2. Divergence and S-unit equations (Verger-Gaugry)

*Source (read in full by proxy; preprint):* J.-L. Verger-Gaugry,
*Divergent trajectories in the 3x+1 problem and a S-units equation*,
[arXiv:2611.14569](https://arxiv.org/abs/2611.14569) (Nov 2026). Assume a
divergent orbit and split it into "waves". A wave starts at a minimum μ
and runs k = v₂(μ+1) odd steps, T^k(μ) = −1 + (μ+1)(3/2)^k. Theorem
1.2(iii): if all wave heights are bounded by some M, the set of primes
generated by the wave minima is infinite. The proof uses the finiteness
of solutions of x + y = w·2^n in S-units (Bennett–Billerey, Math. Comp.
86 (2017)). Conjecture 3.2 concerns the union of
generated prime sets, including factors of μ+1 and all iterates through
the even peak. The minimum μ itself is not a required entry.

**R3 correction, 2026-12-13.** Fix the first iterate in every wave.
The pair μ+1 and T(μ) already suffices, whatever the height. See the
[proof and controls](../Collatz/MOVING.md#wave-primes) and
[Waves.lean](../Collatz/Waves.lean). This overlaps the Moving result.
Periodic +5 examples fail the divergence premise even at bounded height.

## Close prior art for existing rows (literature labels)

* **Rozier–Terracol, *Paradoxical behavior in Collatz sequences*,**
  [arXiv:2502.00948](https://arxiv.org/abs/2502.00948) v4 (2026), read
  for Definition 1.1, Lemma 3.1, Theorem 3.2 and Corollary 3.3. A
  sequence n,…,T^j(n) is paradoxical if 3^q/2^j < 1 yet T^j(n) ≥ n.
  Theorem 3.2: an infinite stopping time gives infinitely many paradoxical
  sequences from starts 2^k·n. The proof uses 1−ε < 3^a/2^b < 1 from
  convergents, the same device as `Ceiling.detect`. Corollary 3.3:
  finitely many paradoxical sequences implies Collatz. Their search
  gives j ≥ 1539, q ≥ 971, the same pair as our record list
  (971,1539) in [OBSERVATIONS.md](observations/OBSERVATIONS.md).
  **Label for the observations row: the record and ceiling
  reformulations are close relatives of published work.** Our
  thresholds are dyadic (2^J > 2·3^d), theirs are T^j(n) ≥ n. Neither
  implies the other directly.
* **Fernández–Ibáñez, *Christoffel words as extremal structures in
  Collatz dynamics*,** [arXiv:2607.24844](https://arxiv.org/abs/2607.24844)
  (read by proxy). Theorem 7.3: among words of length N with r ones, the
  minimum over rotations of C(d) is maximized exactly by the Christoffel
  word. Corollary 8.3, min ≤ 1/(2^{N/r₀}−3), is Eliahou's inequality
  rearranged. No max/min ratio appears, so `Range` (M ≥ 3m+5) stays
  "not found". The extremality theorem could sharpen `Capacity` counts
  for words near the Christoffel word.
* **Petojević–Tamura** [arXiv:2611.39424](https://arxiv.org/abs/2611.39424)
  (abstract): non-merging probability of two nearby orbits of order
  n^{−1/2} for coprime-base Collatz-type maps. Same √ scale as the
  [neighbors](neighbors/) row, which therefore is **known in spirit,
  now with a 2026 preprint**.
* **Tao 2011 blog post** (read in part): Conjecture 3 is the
  Böhm–Sontacchi divisibility. The heuristic expected count is
  Σ binom(a−1,k−1)/(2^a−3^k) ≈ Σ 0.9659^a, which is summable but not
  proved. This is our [concentration](concentration/) barrier: the main
  term is below 1. The Littlewood–Offord section itself was not read
  verbatim.

## Reformulations (no new leverage found)

* **Cellular automata in base 6.** Cloney–Goles–Vichniac (Complex
  Systems 1987) and J. Kari, *Cellular automata, the Collatz conjecture
  and powers of 3/2*, DLT 2012, LNCS 7410, 40–49 (slides read). In base 6
  multiplication by 3 is a reversible one-sided CA, because carries do
  not propagate. Collatz is that CA plus a marker that moves one cell per
  step and injects +1. Rudolph's ×2×3 rigidity concerns the same CA.
  *Relation:* this is the cleanest form of our binary/ternary
  [digit transport](digits/DIGITS.md), since in base 6 both 2 and 3 act
  locally. *Obstruction:* positive integers are finite configurations
  and negatives have a left tail of 5s. This sign distinction is already
  present in Z₂ (dead end 6). Measure rigidity (Rudolph, Host) cannot
  see the countable set of finite configurations.
* **(p,q)-adic analysis.** M. C. Siegel, Part I, p-Adic Numbers
  Ultrametric Anal. Appl. 16 (2024), [arXiv:2007.15936](https://arxiv.org/abs/2007.15936);
  Part II, Ultrametric Anal. Appl. 17 (2025), [arXiv:2208.11082](https://arxiv.org/abs/2208.11082);
  thesis [arXiv:2412.02902](https://arxiv.org/abs/2412.02902) (abstracts
  and Part II in part). The numen χ₃: Z₂ → Z₃ encodes x = C(w)/(2^t−3^a).
  The Correspondence Principle (periodic points are the integer values of
  χ₃ off N) is Böhm–Sontacchi. A (p,q)-adic Wiener Tauberian theorem
  turns periodicity into density of translates. No new 3x+1 result is
  claimed. This is dead end 10.
* **Mahler's 3/2 problem and rational base numeration.**
  Akiyama–Frougny–Sakarovitch, Israel J. Math. 168 (2008); Flatto–
  Lagarias–Pollington, Acta Arith. 70 (1995); Vasilyev,
  [arXiv:2611.20344](https://arxiv.org/abs/2611.20344) (abstract), which
  derives Mahler's question from a question about a Collatz-type map.
  The bbchallenge "Antihydra" machine (BB(6)) halts iff a 3/2-type
  Collatz-like conjecture fails ([arXiv:2509.12337](https://arxiv.org/abs/2509.12337)).
  These share the pseudorandomness of (3/2)^n mod 1 (dead end 3) and
  supply no tools. *Positive use:* Vasilyev's maps with residue classes
  removed **provably** converge. They are friendly controls: a proposed
  barrier should not also apply to them.
* **Logic.** Hieronymi–Schulz, [arXiv:2110.11858](https://arxiv.org/abs/2110.11858):
  the theory of (N,+,2^N,3^N) is undecidable. Karimov–Luca–Nieuwveld–
  Ouaknine–Worrell, [arXiv:2407.05191](https://arxiv.org/abs/2407.05191):
  the existential fragment over Z is decidable (abstract). The cycle
  equation needs x·2^t with variable x, which these structures cannot
  express, so neither result applies. It is a logical shadow of dead
  end 1.
* **Digits of powers.** Lagarias, *Ternary expansions of powers of 2*,
  J. LMS (2009), [arXiv:math/0512006](https://arxiv.org/abs/math/0512006):
  3-adic exceptional sets have Hausdorff dimension 0. Dupuy–Weirich, JNT
  158 (2016). Same 2–3 digit interaction, with dimension tools that are
  blind to single integers.
* **Special 3-smooth representations.** Blecksmith–McCallum–Selfridge,
  Amer. Math. Monthly 105 (1998); Goodwin, [arXiv:1504.03040](https://arxiv.org/abs/1504.03040)
  (read in part). C(w) is a "special representation", unique per level
  (Lagarias). Folklore restatement of the return equation.
* **RCWA groups.** S. Kohl, J. Symbolic Comput. (2008) and dissertation
  (2005): tame vs wild residue-class-wise affine maps, GAP package
  RCWA. Collatz is wild and not injective. No transferable invariant was
  found.

## Not pursued

Transfer-operator spectral-gap preprints (Hateley, Preprints.org 2025),
Chang's reduction to mod-32 mixing ([arXiv:2603.25753](https://arxiv.org/abs/2603.25753))
and the algorithmic-randomness reframings are unrefereed. They restate
dead end 3 or claim spectral gaps we could not check.
