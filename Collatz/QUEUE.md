# Research queue for the next several sessions

**Strategy first:** read [STRATEGY.md](STRATEGY.md) and [HANDOFF.md](HANDOFF.md). Use the checked
adversary factory to look for behaviour that seems absurd at b = 1, and
file each finding as a barrier or a separator.

Read [FAMILY.md](FAMILY.md), the [obstruction index](../obstructions/README.md)
and [AGENTS.md](../AGENTS.md). Work from the repository root. Start at A1
for Lean, B1 for computation, C1 for a direct attack on ordinary cycles,
or D1 for escape. Each section can be pursued independently. Save checked
milestones locally. Record counterexamples just as carefully as successes.

**Status at handoff.** The theorems in Family.lean and Normalized.lean are
checked. A1–A3 below are new paper arguments with small executable examples.
The rest are proposed experiments, questions and deductions to check. No
claim of novelty. The conjecture is open here.

Use T_b on positive integers, halving evens and sending odds to (3x+b)/2.
Unless stated otherwise b is positive and coprime to 6. For a return word
w of t bits and a odd steps let C be its correction and D = 2^t − 3^a.
For a primitive return at x we have D x = b C, gcd(x,b)=1, and
(C,D)=(g x,g b) with g=gcd(C,D). Primitive here concerns scaling.
Check the least period separately. The mirror has negative translation.
Use signed arithmetic when comparing with it.

## A. Build a better adversary factory

**Done (Lean).** A1–A3 are checked in [Pump.lean](Pump.lean): `pump`,
`pump_coprime`, `pump_mod`, `pump_three` (A1 with supplied h), `increment`
(arbitrarily large j and h), `certificate` and `minimum` (A2), and
`two_insertions` (A3): for every M>0 and L there are b ≡ 1 mod M coprime
to 6 and x>L coprime to b whose orbit has minimum x, attained exactly at
multiples of a period T. Hence T is the least period and the whole cycle
lies above L. A2 needs no condition j>t. The statements below are kept
for reference.

### A1. Insert an arbitrarily long even tail while preserving b modulo M

**First Lean assignment.** In a new Collatz/Pump.lean, import
Collatz.Normalized. Assume a primitive return at odd x, positive D,
M>0 and enough twos in 2^t to absorb the power of two in M.
In particular 2^t ≥ M suffices. For any requested lower bound choose
a positive j above it with

    C M ∣ Δ,     Δ = 2^t (2^j − 1).

C is odd by the first bit. Strip the twos from M and use
Progressions.period for 2 modulo C times the odd part. Any sufficiently
large multiple of the period works. Avoid subtraction in Lean by
writing 2^(t+j) = 2^t + C M h.

Append j even bits. Family.zeros preserves C and a. The new D is
D+Δ, so the **same x** returns under

    b' = b + x M h.

Check the affine identity directly with Family.realize. The formula
preserves gcd(x,b')=1 and b' ≡ b mod M. Oddness follows from the
return equation with x,C odd, and 3 cannot divide b' since a>0
and 3 does not divide the new D. First prove this with h supplied.
Then construct j,h arbitrarily large. This avoids computing enormous
gcds. Keep the extra factor x in the congruence, it may be useful.

### A2. Turn the inserted tail into a certificate of the minimum

Choose j>t and b' > 2^t x. During the first t steps the first odd
update gives at least b'/2. No subsequent step loses more than a
factor two. Thus all positions 1 through t are strictly above x.
The last j halvings descend from 2^j x exactly to x. The minimum
occurs only once per lap, so t+j is the least period. Formalize the
minimum first, then least period, then all future times by repeating.
Reuse the induction ideas of Family.floor_bound, which is private.
Prove a public general trace lemma if another module needs it.
Test with `python3 scripts/pump.py`. Do not evaluate the general
construction by expanding huge powers.

### A3. Two insertions give genuine counterexamples to local tests for b=1

**Highest priority payoff.** For every M>0 and L, construct b>L
congruent to 1 modulo M with a primitive cycle entirely above L.
This is stronger in a different direction from Family.periodic, which
only guarantees coprimality with a chosen modulus.

1. Repeat the ordinary 1 → 2 → 1 word k≥2 times, with 4^k≥M.
   Its C=D=4^k−3^k. Apply A1 at x=1 with modulus 4M. If needed
   enlarge k so 4^k≥4M. Take b₁ arbitrarily large.
2. On that new orbit the first two bits are 10, and the next bit
   is 1. Rotate by two steps. The new start x=(3+b₁)/4 is odd,
   can exceed L, and is coprime to b₁ since any common divisor
   divides 3. Prove rotation by splitting and rejoining traces.
3. Apply A1 and A2 at x with modulus M. This second insertion
   makes x the minimum. The new b still agrees with 1 modulo M.

For a concrete check M=8 works already with k=2 and first increment
j=3 using modulus 8. This gives b₁=17, x=5. The second increment
12 gives b₂=74897 and least period 19. A separate small seed is
b=2521, x=31, period 50, with 23 odds. It agrees with 1 modulo
every number from 2 through 10 and has minimum 31.

This would defeat proofs using only finitely many fixed congruences
of b, positivity and a large absolute minimum. The new b is enormous
relative to the minimum. A proof using x/b can survive this test.

### A4. Preserve a whole finite computation modulo m

**Done in Lean.** [Imitate.lean](Imitate.lean): `run_mod` (states agree
mod 2^j m after i steps when b and x agree mod 2^(j+i) m), `parity_mod`
(parities agree before step k), and `imitate`. For any T_b cycle through
x and any k, m>0, N, `imitate` gives a T_b' cycle through the same x with
b' ≡ b mod 2^k m and b' > N. Its word begins with the old cycle repeated
2^k m times, and its states agree mod 2^(k−i) m for i ≤ k. The seed caveat
below is unchanged: the theorem copies the data of a cycle one already
has, so it gives no information about an unknown ordinary b=1 cycle.

If two translations agree modulo 2^k m, and starts do too, then
the states at step i≤k agree modulo 2^(k−i)m. Prove by induction.
Use A1 with modulus enlarged by 2^k m after repeating the seed word
enough times. This lets a specified positive cycle imitate its old
local residue data through k steps. Mind the seed. Starting from 1
only gives the old alternating pattern. Starting from an unknown
ordinary cycle assumes the very object under investigation.

### A5. The ambitious combined target

**Done in Lean.** `Combined.combined` (Std) proves the combined target
from `Combined.Sieve`. The optional Mathlib check
(`bash scripts/check-sieve.sh`) proves Sieve, so `Collatz.SieveProof.combined`
is unconditional, as is the prefix-uniform `uniform` (one b for all
prefixes of length ⌊t/8⌋) and the counting form `census` (at least
2^⌊t/8⌋/(5gt) starts per prefix; the paper has 3g(t+1)). See A5.md,
checkpoint 4.

**Update.** A [paper proof](A5.md) gives the combined target and a stronger
simultaneous version. A second review found no error, and sampled exact
cycles from `scripts/a5check.py` pass every assertion. Lean covers only
the lemmas in PairSums.lean. On paper this implies A3, so A1–A3 are now
the route to a fully checked statement rather than new mathematics.

Can b ≡ 1 mod M, min x > Lb, and a prescribed parity subword all
be achieved together? Family.normalized gives the last two. A3
would give the first and an absolute floor. Simple insertion ruins
the ratio. First try M=8, then 24 and 120. Search reduced fractions
C/D, recording g modulo M as well as b. For t≥3 the odd D is
5 or 7 mod 8, so b ≡ 1 mod 8 forces g ≡ D mod 8. Searching only
g=1 misses every success. A counterexample to the combined target
would be interesting if supported by an arithmetic obstruction.

## B. Computational work with reusable outputs

### B1. Enumerate primitive necklaces exactly

Build a small Python tool. Enumerate binary necklaces up to length
18 initially, reject proper powers and D≤0, compute C by scanning
bits forward, then reduce C/D. Cross-check every row by running the
map and verifying the word, return, minimum, and gcd. Include all
rotations when comparing local features. Save small witnesses and
commands, not a bulk dump. Regression cases are Family.examples.
Report separately the number of words, rotation classes and maps.

### B2. Search near the boundary efficiently

For each t choose the largest a with 3^a<2^t by integer arithmetic.
Try mechanical words with bits floor((i+1)a/t)−floor(ia/t), then
perturb by one or several adjacent swaps. Track min x/b as an exact
fraction. For large t use sparse samples with fixed random seeds.
Ask which examples pass A5, and how the best floor changes when
bounding b. Keep the denominator bound and the period bound separate.
A search failure has no force outside the sampled set.

### B3. Compare several basins at fixed b

For b=5,13,17,25,121,2521 and the mirror, label small starts by
eventual cycle, leaving timed-out starts unknown. Separate gcd(x,b)
classes before comparing basins. The trivial scaled cycle through b
is a poor control. At b=5 the cycles through 1 and 23 are both
primitive. Ask which proposed boundary or transport certificates
reject both of these components coexisting. Replay the same statistic
on b=1 with exactly the same observation budget.

### B4. Produce a small adversarial regression suite

For each new proposed lemma record its quantifiers, map assumptions,
the first violated premise on each example, and the smallest witness
if the claim itself fails. Include the ordinary 1 cycle, mirror 5 and
17, positive b=5 with two primitive basins, b=13 with minimum 319,
the 2521 residue mimic and the two-insertion example. Check short
laps by Lean kernel reduction. Keep large searches outside the audit.
Do not classify an orbit as divergent after a timeout.

## C. Use the exact denominator against an ordinary cycle

### C1. A local exclusion lemma for two returns

**Done (Lean), Exclusion.lean.** `block` is the concatenation identity,
`divides` gives D | b(C_u − C_u') when D is coprime to 6 (stated with
C_u' ≤ C_u to stay in Nat), `swap` gives D | b for an adjacent 10 ↔ 01
swap, and `ordinary_swap`: at b=1 two returns of the same length and
weight differing by one adjacent swap force t=2, a=1. The lemma ignores
the sign of b, so it holds verbatim for the mirror and cannot separate
it from the plus map. Its use is local exclusion inside C2.

Take equal-length, equal-weight return words with the same b.
If they differ only in a contiguous block of length k with equal
odd count, their corrections differ by 2^i 3^j times the difference
of the block corrections. Since gcd(D,6)=1, D/gcd(D,b) divides
that block difference. In particular for b=1 distinct corrections
must be separated by at least D. Formalize a concatenation formula,
then this divisibility lemma, then the adjacent-swap case. Handle
D=1 explicitly. The existing private swap proof in Normalized.lean
only treats a terminal swap. Distinct equal-weight words have distinct
corrections by recovering the first bit modulo two and recursing.

### C2. Try to force a forbidden pair from rotations

**Closed, archived in [obstructions/rotations](../obstructions/rotations/).**
`prefix_equiv` shows C1's divisibility after rotation is equivalent to the
prefix congruence x ≡ x' mod 2^|p|, and the size estimates coincide via
D(x − x') = 2^|p| b (C_u − C_u'). The new estimate is never stronger.

Every rotation of a hypothetical b=1 cycle is another integral
return. Find the longest common cyclic substring of distinct
rotations. Rotate the common part into a prefix, apply C1 to the
complement, and bound its correction using its actual odd positions.
Compare the resulting inequality with the simpler observation that
equal parity prefixes of length h force the starts to agree mod 2^h.
Drop this route if the new estimate is always weaker. Random words
need only logarithmic common prefixes, so a long-repeat premise must
come from dynamics. Do not silently assume it.

### C3. Use two modular filters simultaneously

For primes dividing D, C must vanish modulo the full prime powers
at b=1. Build a finite-state dynamic program over position, odd
count and C modulo a selected divisor of D. Add a prefix condition
for a cycle starting at its minimum, derived from the exact affine
identity. Benchmark rejected words against each filter alone.
If the modulus is tiny relative to the candidate count, predict
the surviving count before scaling up. This is a finite sieve unless
someone proves uniform savings. D prime and D=1 are separate tests.

### C4. Count repeated divisibility across rotations honestly

If D divides C for one rotation, the condition propagates to all
rotations. Prove the one-step relation and identify the dependent
congruences before multiplying probabilities. Then ask whether
**partial** corrections for overlapping blocks provide independent
constraints using positivity and a known minimum. Test on b=5
with D replaced by D/gcd(D,b). Discard any argument that counts
the same congruence t times.

### C5. Look at the easiest missing denominator

**D=1 done (Lean).** `Invariants.unit_denominator`: 2^t = 3^a+1 with a>0
forces t=2, a=1. Fixed D>1 is open.

D=1 means 2^t−3^a=1. For a>0, t≥3 is impossible modulo 8.
Check t≤2 by hand and formalize. Then treat fixed D>1 by bounding
t using the order of 3 modulo increasing powers of two, or by
conditional abc as in the sparse archive. A bound for fixed D
does not bound D itself. Aim for a uniform statement with the
dependence on D printed explicitly.

## D. What would a counterexample let us construct?

### D1. A basin that hits every progression yet avoids every scaled trap

**Invariance done (Lean).** `Invariants.gcd_run`: for b coprime to 6,
gcd(T_b^k x, b) = gcd(x, b).

**Outcome (2026-12-13): not a separator.** `Invariants.class_run` (Std,
b odd): 2^k·T_b^k(x) ≡ 3^a·x mod b. So the class of x in ℤ/b modulo the
subgroup ⟨2,3⟩ is invariant along orbits. This is finer than the gcd:
for b = 23, 47, 71, where ⟨2,3⟩ has index 2, the Legendre symbol mod b is
invariant too. `scripts/basin_classes.py` (b ∈ {1,5,7,23,25,35,47,71},
moduli d ≤ 25, 14 targets, depth 34) finds that ancestors of m hit x mod d
**exactly** when some x+dj is in the class of m: 0 mismatches in 9408
cases. *Conjecture D1′:* for b coprime to 6, `uniform_time` holds for T_b
for each target m prime to 3, restricted to the j with x+dj in the class
of m. At b = 1 the restriction is empty, so the b = 1 property is a
specialization, not an anomaly. The b > 1 defect is the reduction mod b
of the affine identity, and every fiber shares it. Proving D1′
(generalize `family`/`no_block` to T_b) is routine but long and can be
delegated. It would only confirm the barrier.

For any prime p dividing b, divisibility by p persists under T_b.
In fact gcd(x,b) is invariant when gcd(b,6)=1. Prove this once.
A primitive b>1 cycle's basin therefore misses 0 mod p. For b=1,
Progressions.uniform_time puts an ancestor of every target coprime
to 3 in **every** progression. Thus a bad ordinary component would
have a property absent from every primitive factory example with
b>1. This also applies to an escaping component after an odd step.
The mirror can still pass this test. Any contradiction needs a
second ingredient sensitive to the sign.

### D2. Quantify steering in a growing modulus

**Explicit time solved in optional Mathlib.** [R6](../obstructions/HORIZON.md#every-progression)
gives 48d² + floor(log₂ x) for every progression, including x = 0
with Lean's convention. The height bound is exponential in d².

**Intermediate bounds.** See [H1](../obstructions/HORIZON.md#composite-steering)
for checked prime and composite cases, including the obstruction for
two fixed affine maps. [R2](../obstructions/HORIZON.md#exceptional-primes)
handles prime moduli with ord_q(4) a power of three.
[R7](../obstructions/HORIZON.md#all-moduli-coprime-to-six) gives
24q² + 10q + 2 log₄ x for every q coprime to six.
[R5](../obstructions/HORIZON.md#ternary-unit-classes) covers q·3^k
when x is prime to 3. The general Std theorem remains nonconstructive.

**Partial (computational).** [steer.py](../scripts/steer.py) computes
τ(q,m), the first t at which some multiple of q has T^t = m, by exact
reverse BFS. Results for 5 ≤ q < 3000 coprime to 6 and m ∈ {1,5,7}:
τ − log_{4/3} q lies in [−17, +9.3] with mean in [−1.7, 0.5]. The smallest
multiple at that first depth has size at most q^2.75 for q > 100. So steering costs about
the depth at which the inverse tree has q elements: equidistribution,
not better. The general upper bound for x = 0 is 48q².

[R8](../obstructions/HORIZON.md#height-frontier) measured the height frontier: it records basin density only, and disjoint mirror and +5 basins pass every per-class time–height test. A collision needs density estimates, not steering.
Try steering one bad
ancestor and one known good ancestor into the same short interval.
Reaching the same residue is insufficient. A useful collision must
force the same integer or a proved merger before the budget expires.
The neighbors archive explains the time obstruction.

### D3. Exploit the least bad start with a normalized inverse tree

Assume a least bad n. Every positive ancestor of every forward
iterate is at least n. Generate odd predecessors (2^a y−1)/3
and prune branches divisible by 3 if further odd predecessors
are needed. Track the smallest ancestor relative to n across
several successive forward points, sharing congruence information.
First recover known exclusions in obstructions/least. Then require
a genuinely new infinite residue family or a growing depth bound.
Test on the smallest primitive component disjoint from 1 at b=5.
Using a finite fixed depth alone is unlikely to suffice.

### D4. Escape-specific test using fresh suffixes

Growth.multiplier_diverges and expanding_suffix give a nonrepeating
suffix with every prefix multiplier above one. The cycle factory
cannot maintain this around a full lap. Measure the longest such
prefix in adversarial cycles versus their length and height. Try
to bound the length using **absence of repeats and a small fixed b**
together. The normalized factory realizes arbitrary finite words,
so a bound independent of starting height needs exceptional care.
Compare any proposed bound to the all-odd starts 2^k−1.

### D5. Separate fast escape from slow escape before using Diophantine tools

Read the [overlap note](../obstructions/overlap/JOINT.md). If
log x_t=o(t), the shared gcd is already subexponential. For a
positive limsup of log x_t/t, choose record times of log x_t−ct
for a smaller positive c. Every backward suffix ending at such a
record grows at least exponentially over its length. Formalize
with integer powers, then test whether sparse or dense patterns
are forced. Positive limsup alone gives no uniform forward rate.
Drop a proposed contradiction if long all-odd runs reproduce all
its finite hypotheses with growing initial height.

## E. Conditional inputs from the December 2026 manuscripts

Results conditional on the unrefereed openai/math claims are acceptable,
as explicit hypotheses, never axioms. **Most of this is already done:**
`Diophantine.ABC q B` ([DIOPHANTINE.md](../obstructions/sparse/DIOPHANTINE.md)),
`Plane.Vojta` ([JOINT.md](../obstructions/overlap/JOINT.md)) and
`Sparse.cycles` (abc + Subspace give bounded period for cycles with
boundedly many turns). Read those before adding anything.

What the release actually states in Lean (lean/OAI/NumberTheory, read
2026-12-13, manuscripts themselves not read). **Update:** Theorem A was
built at commit 0a7d702 with standard axioms only, and implies our
`Diophantine.ABC q B` for every q (scripts/check-oai-abc.sh).
Vojta Theorem A (`Vojta.Main.truncated_height_inequality`) and Theorem B
(`Vojta.Unbounded.sharp_higher_abc`, n-term abc with exponent 1+ε off one
hypersurface P(n,ε)) also build with standard axioms only. Their
specializations to our integer statements are not yet formalized; see
BACKLOG.

* `abc.variants.lt_constant_mul`: ∃ K for each ε, no formula.
* `ABC/Effective/Main.lean`, `explicit_abc_bound`: c ≤ cutoff δ · rad^(1+δ)
  for coprime a+b=c, with cutoff computable for rational δ.
* `Vojta/Main.lean`, `truncated_height_inequality` (Theorem A): the
  constant C and the proper closed exceptional set Z are existential.
  As stated it is **not** effective. Theorem B and strong Bombieri–Lang
  likewise have existential constants.

Assessment. Effectivity of abc alone does not move any obstruction row.
Cycles with boundedly many turns are already excluded effectively and
unconditionally by Baker's method (Simons–de Weger m-cycles). Every row
stops at an **unbounded** number of turns or at a radical cost t+o(t),
and an explicit K_ε changes only constants there. A new conditional
direction must name an inequality whose strength grows with the number
of turns. Candidates: a higher-dimensional Vojta on a variety whose
dimension grows with the turns (then Z and C depend on the dimension,
so uniformity is the whole problem), or abc for n-term sums with a
dimension-uniform exponent. The second is known false in general
(Browkin–Brzeziński examples), so check the exact formulation first.

## F. Strengthen the factory with Lagarias-type counting (2026-12-13)

Read [PRIMARY_SOURCES.md](../obstructions/PRIMARY_SOURCES.md) first,
including its "Verification notes". Most of Lagarias 1990 is already in
Lean in the CC BY 4.0 Merle stack. Do not redo Thms 2.1, 3.1, 3.2, 3.4,
3.5, 4.1 or 4.2.

**Done.**

* `Fiber.correction_inj` (Std): fixed-weight injectivity (Lagarias
  Cor. 2.1a).
* `Fiber.realize_reduced` (Std): each word is a primitive T_b cycle with
  b = D/gcd(D,C), high when (3L+1)D ≤ 3^a.
* `SieveProof.fiber_count` (Mathlib): one b ∣ D carries ≥ #W/τ(D) starts
  extending a prefix u, all values > L·b, on ≥ #W/(t·τ(D)) distinct
  orbits. This is the finite core of Lagarias Thm 3.3 with minima and
  prefix. b's residue is **not** controlled.

**F1 (routine, Mathlib, delegable).** Asymptotics of `fiber_count`.
#W = binom(t−|u|, a−count u). Even the crude τ(D) ≤ 2√D gives
≥ 2^((H₂(φ) − 1/2 − o(1))t) ≈ 2^(0.45t) orbits. That already beats A5's
2^(t/8), without residue control. Then τ(n) = n^(o(1)) (check Mathlib
for a divisor bound) gives exponent H₂(φ) ≈ 0.95. Choose t,a by the
existing `Combined.window`/`Powers` machinery so that (3L+1)D ≤ 3^a.

**F2 — checked for every block length (2026-12-13).**
`SieveProof.entropy` (optional/sieve/Sieve/Entropy.lean; Std side
`Combined.frame_gen`, `Collatz/Slots.lean`): for M, r prime to M, L and
every c, there is g such that for arbitrarily long t one b ≡ r mod M
carries, for **every** prefix p of length ⌊t/8⌋ (g is chosen **before** c), a list X of distinct
starts of primitive T_b cycles of length t above L·b beginning with p,
with 2^N · #classes ≤ 5gt·|X|. Here the completion is a zero pad and
N = ⌊(t−⌊t/8⌋)/(c+2)⌋ blocks (a mixed slot 10/01 and c free bits), and
#classes = #{free bits with total weight a} = C(Nc, a−s−N)
(`SieveProof.entropy_binom`, checked). *Informal asymptotics:* the exponent
(1/t)·log₂(2^N C(Nc, a−s−N)) tends to (7/8)·H₂((a−s)/(t−h)) as c → ∞,
with loss O(1/c). Worst prefix (s = 0): c = 2 gives ≈ 0.358, c = 8 ≈ 0.624,
c = 64 ≈ 0.730 against the cap ≈ 0.747; A5 gives 1/8. Since g does not
depend on c, taking c → ∞ gives, for one g and every ε > 0, arbitrarily
long t with ≥ 2^((cap−ε)t) starts per prefix: the exponent form of F2
(informal step: the binomial asymptotics). The [finite fraction theorem](ASSESSMENT.md) now implies the single
sequence by taking R increasing and t strictly increasing. This
controls the loss relative to each prefix's own completion count.

**F2 (original target, now obtained for return times).** For M, r prime to M, and
L, there is g such that for arbitrarily long t (with a = the weight fixed
by t) one b ≡ r mod M carries, for **every** prefix u of length
h = ⌊t/8⌋ and weight s, at least 2^(−o(t))·C(t−h, a−s) primitive T_b
cycles of length t above L·b, i.e. a subexponential fraction of all
completions of u. *Correction (2026-12-13):* an earlier version asked
for 2^((H₂(φ)−o(1))t) per prefix. That is impossible: a prefix leaves only
C(t−h, a−s) ≤ 2^((7/8)t) completions. The uniform exponent is
min_s (7/8)·H₂((a−s)/(t−h)) ≈ (7/8)·H₂(8φ/7) ≈ 0.747 (worst case s = 0;
s = h gives ≈ 0.859). H₂(φ) remains the right exponent for F1, which
fixes no prefix. Heuristically each completion lands in the fiber D/g
with probability ≍ 1/g up to τ(D), so a 2^(−o(t)) fraction is the
natural target. Historical proof plan (superseded by the block proof):
1. Classes. Fix disjoint 2-slots after the prefix. A class fixes all bits
   outside the mixed slots (10 or 01). Swapping inside a slot changes C
   by ±2^pos·3^(ones after), a unit times a coefficient.
   **Checked (Std, `Collatz/Slots.lean`):** `correction_fill` gives
   C(fill bs cs) = C(fill bs []) + Σ c_j 2^(p_j) 3^(s_j). `count_fill`
   and `length_fill` show that weight and length do not depend on the
   choices. `slots_chain` gives consecutive slots p' ≥ p+2, s' < s and
   s − s' < p' − p, which is exactly `chain_large`'s `rel` with
   d = p'−p, e = s−s'. **Checked (Mathlib, `SieveProof.class_hits` in
   Sieve/Classes.lean):** if the slots of a class contain m disjoint runs
   of H+1 consecutive slots with 2^d + 3^e ≤ K, and q < 3^H (q prime to
   6), then #{fillings with C ≡ r mod q} is within 2^n cos(π/K)^m of 2^n/q.
   **Also checked:** `class_large` (if the first l slots, with the common
   factor 2^(p_0)3^(s_(l−1)) removed, span less than p, then at most
   2^(n−l) fillings have p ∣ C; uses `Slots.correction_fill_inj`) and
   `core_abstract` (`core` for any C, with the Fourier and large-prime
   estimates as hypotheses). So the per-class sieve is assembled from
   checked parts.
   **Checked:** `class_sieve` (Sieve/ClassSieve.lean), the per-class
   instantiation: if g(4^l)^R < 3^H and the first l slots span < 4^l,
   #{fillings with g ∣ C, g·p ∤ C ∀p∈S} ≥ 2^n/g·(1/(m'+1) − log(m'+1)^(R+1)/(R+1)!)
   − (m'+1)^R 2^n cos(π/K)^m − |S| 2^(n−l), m' = #{p ∈ S, p < 4^l}.
   Remaining for F2: step 2 (most completions lie in classes with m ≥ ct
   runs, B bounded), and the sum over classes with the prefix and the
   high-minimum window from `frame`. Natural classes: pair up the
   positions after the prefix; a class fixes which pairs are mixed and
   the bits of the unmixed pairs, so every completion lies in exactly
   one class and all fillings of a class have the same weight
   (`count_fill`). The slot gap is 2·(1 + unmixed pairs in between), so
   bounded gaps mean no long runs of unmixed pairs; a pair is mixed with
   probability ≈ 2φ(1−φ) ≈ 0.47 at density φ.
2. Most words of density ≈ φ have ≥ ct mixed slots with gaps ≤ B
   (large deviations). The leftover classes are negligible.
3. Fourier in a class. Consecutive coefficient ratios are 2^d/3^e with
   d,e ≤ B, not exactly 4/3. Generalize `block_large`/`small_step`: small
   centered residues force 3^e r' = 2^d r exactly, then growth by
   ≥ (4/3)-ish factors over H steps. This gives a cosine constant
   κ_B < 1. This is the real work. Compare Tao 2011 Prop. 7.
   **Checked (Mathlib, `SieveProof.chain_large` in Sieve/Chain.lean):**
   if 3^(e_i) c_(i+1) = 2^(d_i) c_i, 2^(d_i)+3^(e_i) ≤ K, c_0 is a unit
   mod q (q prime to 3), f ≠ 0 and q < 3^(Σe), then some f·c_i with
   i ≤ H is K-large, so by `norm_one_add_char_K` its character factor
   is ≤ 2cos(π/K). For B-bounded gaps K = 2^B+3^B, and H ≈ log₃ q
   steps suffice. This is shorter than the log_(4/3) q in `block_large`.
   Still open: the per-class product bound that replaces
   `no_block`/`hits_close` (disjoint chains of length H across the
   mixed slots), then step 4.
4. Sieve as in `core`, uniformly over classes. Sum over classes.
The residue, prefix and minimum guarantees are inherited from `frame`.
Do **not** replace A5 by the pigeonhole count, which loses the residue.

**F3 (negative, informal argument, not in Lean).** The hybrid "pigeonhole over the cofactor
e = gcd(C/g, D/g)" cannot beat the sieve. Residue control needs
e ≡ 1 mod M, and only e = 1 is controlled, by the sieve itself. So
improvements must enlarge the free family (F2), not the fiber step.

## Suggested handoff order

**Latest (2026-12-13):** F1 is routine and delegable. F2 is complete for return times. Read
[the assessment](ASSESSMENT.md) before extending the factory. For separators, see the fiber view in
STRATEGY.md: every candidate must fail for some fiber b < D. Rotation
closure, swap-independence and concentration do not.


0. A5 is fully checked: Std modulo `Combined.Sieve`, and Sieve proved in
   the optional Mathlib check (A5.md checkpoint 4).
1. A1–A3 are done in Pump.lean, and the word algebra of A5 in PairSums.
   A4 is done in Imitate.lean.
2. B1 and B2 can run independently.
3. For direct Collatz work: C1, D1 invariance and C5 at D=1 are done.
   C2 is closed (equivalent to the prefix congruence). Continue with D2.
   Keep the mirror and both primitive b=5 components in the tests.
4. After each substantial attempt update this queue with the exact
   theorem, counterexample or missing inequality. Move exhausted lines
   to the obstruction index. A successful adversary theorem is useful
   even when it closes the attempted proof route.
