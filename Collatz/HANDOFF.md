# Handoff, 2026-12-13

Single entry point. Read this section, then the linked note for the
active lead. Everything below "Established" is older background.
Open work, and who is doing it, is tracked in [BACKLOG.md](BACKLOG.md).

## Active lead

[Moving binary forms](MOVING.md), Lean module [Moving.lean](Moving.lean).
Under the explicit hypothesis `MovingBound r K` (a uniform abc-type
bound for products of linear forms, from the claimed abc manuscript,
Theorem B), `Moving.log_window` shows: if x > 2^((N+1)·rate d K), then
fewer than 2d positions among the first N+1 steps (odd inputs for x,
all steps for 2x+1) have rad(z)^d ≤ z^(d−1). `Moving.escape` applies
this to all late starts of an escaping orbit. Open: force a
counterexample to produce many highly repeated prime factors. See the
end of MOVING.md for why smoothness or parity averages do not suffice.

**R9, Astra.** [New wave primes](MOVING.md#new-primes-in-a-long-odd-run).
Under abc at q=3 and x+1=2^k m with m ≤ 2^k, `Waves.isolated_prime`
forces a prime absent within a radius of order √k at every position
of a sufficiently long run. No contradiction with escape follows.

**R3, 2026-12-13 (Astra).** [Wave primes](MOVING.md#wave-primes).
`Waves.cofinal` and `Waves.escape` remove the wave height restriction
from the finite-support obstruction using only `Diophantine.ABC 1 B`
for the arithmetic step. The first pair suffices. The unresolved step
is to force repeated prime factors or restricted support. Infinitely
many distinct primes give no positive density bound.

**R10, Claude (done).** [Residue-polynomial maps](polymaps/POLYMAPS.md) (active again for the computability classification, R11).
For odd branches
x·h(x), `Polymaps.dichotomy` gives eventual periodicity or escape to ∞,
and `periodic_iff` gives the cycles. Mersenne, triangular-basin
(`tri_classification`, named `BugeaudShorey`) and Ramanujan–Nagell
examples are classified. Quadratic sweep: multi-odd cycles exist outside
the chain class. Nothing transfers to 3x+1 (its odd branch has F(0) ≠ 0).

**R11, Claude (done; follow-ups R12–R14 in the reserve).** [Computability classification](polymaps/COMPUTABILITY.md)
of residue-polynomial maps.
Affine hardness (Conway, Kurtz–Simon Π₂) transfers and degree adds no
arithmetical complexity. In the chain class the dichotomy holds for every
h, yet `halting_reduction` encodes halting with a computable h, while
`decide_correct` decides when the power-of-two values of h are bounded.
`Universal.halts_iff_fixed` answers Q1: maps whose expanding branches are
all quadratic, with contractions x/2 and x/3, simulate two-counter machines.
`Universal.per_iff` (R17) gives the PER version: the orbit is eventually
periodic iff the run halts or loops.
Open: Q1′ (a single contraction prime); R12 found a single-step no-go
(one polynomial step plus stripping by one prime carries one counter),
extended to uniform multi-step transitions through nonlinear squarefree
branches; the open escapes are listed in COMPUTABILITY.md.
R14 (done): linear chain maps (x+c)/2 classified in Lean for every c < 8,
and uniformly (`lin_uniform`) for odd c ≥ 3 modulo the preimage equations
at the finitely many special w (2^(w+3) ≤ c² + 23).
R16: h = ((y+1)/2)² classified under `SquarePre` (no odd v ≥ 3 with
v³ − oddPart(v² − 1) a power of two; none below 2^1999).
R18: all exponents ((y+1)/2)^n via `pow_classification` under `PowPre n`.
For n ≥ 2, any counterexample has a Wieferich prime factor (optional
Mathlib `wieferich_of_sol`, by lifting the exponent). The known ones,
1093 and 3511, do not suffice (informal plus script), and others exceed
6.7·10^15.
(`lin_generic`, `lin3/5/7_classification`, `tri_classification`).
R13 (done): `OnePrime.decidable_mulMap` decides PER and DIV for
multiplicative maps x ↦ a_r·x/p^(j_r) with one contraction prime, via
multiplicative-recurrence certificates x_(t+P) = λ·x_t; R15 adds REACH
(`decidable_mulMap_reach`).

## External inputs, status 2026-12-13

* `Diophantine.ABC q B`: **derived for every q** from the openai/math
  Lean proof of effective abc (standard axioms only), in the separate
  check `bash scripts/check-oai-abc.sh` (Lean v4.34.1, Mathlib d13f23b).
  The main Std build still takes it as a hypothesis.
* `Plane.Vojta`, `Moving.MovingBound`, `Sparse.Subspace`,
  `Range.LogBound`, `Spacing.PowerGap`: still hypotheses. The release's
  Vojta Theorem A is axiom-clean but not specialized. Its sharp higher
  abc is specialized to coprime integer tuples as `higher_abc_int`
  (optional/oai-abc/HigherAbc.lean): n-term abc with exponent 1+ε off one
  hypersurface depending on n. No module uses it yet.

## Other checked lines, newest first

* **R8, Claude.** [Height frontier](../obstructions/HORIZON.md#height-frontier):
  smallest ancestors per class reflect only basin density (≈ q·ln q/δ).
  Disjoint mirror and +5 basins pass every per-class time–height test,
  so D2 collisions reduce to unknown density bounds. D2 is closed as a steering question.

* **Question 3 closed** (R6, Astra). [Every progression](../obstructions/HORIZON.md#every-progression)
  has a witness within 48d² + floor(log₂ x) steps for every target
  prime to 3. Optional Mathlib `Collatz.Steer.uniform_time_all` and
  `uniform_height` have no external hypotheses. R8 measured the minimum
  height as depth increases. Separate witnesses need not merge.

* [Ternary unit classes](../obstructions/HORIZON.md#ternary-unit-classes)
  (R5, Astra). `Steer.uniform_time_ternary` handles q·3^k and x prime
  to 3 with a logarithmic offset cost. R6 applies it after forcing
  one odd step, since the image of an odd input is prime to 3.

* [All moduli coprime to six](../obstructions/HORIZON.md#all-moduli-coprime-to-six)
  (R7, Astra). Optional Mathlib `Steer.uniform_time_coprime` gives
  24q² + 10q + 2 log₄ x for every such q.
  The same-integer collision in D2 remains open.

* [Exceptional primes](../obstructions/HORIZON.md#exceptional-primes)
  (R2, Astra). `Steer.uniform_time_exceptional` covers prime q ≥ 5
  with ord_q(4) = 3^(i+1). The intermediate inverse need not be ready.
  An extra block of doublings restores readiness. R7 combines the orders.

* [Composite steering](../obstructions/HORIZON.md#composite-steering)
  (R1, Astra). Optional Mathlib `Steer.uniform_time_composite` uses two
  affine maps with a unit swap difference. `affine_trap` explains why
  these moves can stall at exceptional factors. D2 still needs a collision.

* [Explicit steering, H1](../obstructions/HORIZON.md#h1-steering-by-sumsets-of-a-multiplicative-subgroup):
  `Collatz.Steer.uniform_time_level` (optional Mathlib) gives an explicit
  T in `uniform_time` for prime d = q ≥ 5, unless ord_q(4) is a power
  of 3, via Cauchy–Davenport at 3-adic level v₃(ord_q 4). R6 supersedes the restriction on q.

* [Ternary bands and ordered cycle states](RANGE.md): M ≥ 3m+5 for
  nontrivial cycles unconditionally; M > 3.005m, √t upward crossings
  and lap fractions under the external Rhin-type `Range.LogBound` (Ratio.lean).
* [Observation quotients](../obstructions/observations/OBSERVATIONS.md) (moved to obstructions): exact finite tests for
  escape through late windows; ceiling crossings; mirror shadows under
  uniform expansion; sparse crossing origins on every escape.
* [Binary/ternary digit transport](../obstructions/digits/DIGITS.md) (moved to obstructions), [parity block
  counts](FACTORS.md), [uniform expansion](CENTERED.md).
* Older: [ternary maximum](../obstructions/ternary/MAXIMAL.md) (moved to obstructions), [assessment](ASSESSMENT.md),
  [strategy](STRATEGY.md), [ternary competitors](../obstructions/ternary/TERNARY.md).

## Stalled

[Arithmetic tensors](../obstructions/tensors/README.md); all rows in
[the obstruction index](../obstructions/README.md). Literature labels
are in [LITERATURE.md](../obstructions/LITERATURE.md).

## Review log

Per-session detail is in the commit history and the Done list of
[BACKLOG.md](BACKLOG.md). Lasting findings from reviews:

* Statement-level review of every module since 99529e8, including
  Waves, WaveSupport and the optional steering modules, found no
  quantifier gaps (Claude, through 5b516b6). A proof-level pass was not
  done; Lean checks the proofs.
* **Vacuous hypotheses.** `Diophantine.ABC` once lacked 0 < R and was
  false (R = 0), making every abc-conditional theorem vacuous;
  `Plane.Vojta` had the same defect. Both fixed. Before trusting a new
  named hypothesis, refute it on degenerate instances first.
* A factor-2 error in the H1 cost (2e+1 shortcut steps per steered
  step) was found and fixed; the prime bound is 12(q−1), not 6q.
* The paper derivations of MovingBound, Subspace and Plane.Vojta were
  checked against the primary statements (MOVING.md, SUBSPACE.md,
  JOINT.md). `higher_abc_int` cannot replace Subspace.
* Terras 1976 and Eliahou 1993 need a human download (403 to automated
  fetches); see BACKLOG Literature.
* 2026-12-13: the harness restart was verified.
  R4 checked: `Steer.uniform_time_v3` (optional Mathlib) removes the
  membership hypothesis of H1 at level v₃(ord_q 4) for every prime q ≥ 5
  whose ord_q(4) is not a power of 3.

## Established and verified in Lean

Every theorem listed here depends only on propext, Classical.choice and
Quot.sound (see `scripts/Audit.lean` and `optional/sieve/Audit.lean`).

* **A5, full paper claim (optional Mathlib):** `SieveProof.combined`,
  `.uniform` and `.census`. One g, and for arbitrarily long t one b ≡ r mod M
  serves every prefix of length ⌊t/8⌋ with ≥ 2^⌊t/8⌋/(5gt) distinct starts
  on primitive cycles above L·b. In Std the same results are conditional
  on a stated sieve hypothesis: `Combined.frame`, `uniform` and `census`.
* **A4:** `Imitate.imitate`. **C2 closed:** `Exclusion.prefix_equiv`.
* **Fiber count:** `Fiber.correction_inj`, `Fiber.realize_reduced` and
  `SieveProof.fiber_count` (Lagarias Thm 3.3 core with minima and prefix).

## Known in the literature (do not reclaim)

* Every word is a cycle for some b (Böhm–Sontacchi, Lagarias).
* Exponentially many cycles for one b: Lagarias has b^(1−ε).
* Concentration bounds (Lagarias 4.1–4.2), padding (Lagarias 3.4).
* Most of Lagarias 1990 is already in Lean (Merle stack, CC BY 4.0).

What we have not found in print is the A5 combination: residue of b,
minimum above L·b, and one b serving all prefixes with a count.

## Promising

* **F2, entropy A5: checked per block length c** (`SieveProof.entropy`).
  Exponent → the per-prefix cap ≈ 0.747 as c → ∞ (0.358 at c = 2,
  against A5's 1/8); one g serves all c. Explicit binomial form: `entropy_binom`. The stronger
  `SieveProof.fraction` gives the diagonal sequence directly by its
  quantifiers. See also `Capacity.budget` for the reverse bound;
  `SieveProof.tradeoff` combines both: 3·binom(t,a) ≤ 2^loss·5gt·(9L+4)·b·a·t.
* **F1 (routine).** The asymptotic form of `fiber_count`.
* **Separators.** Use the fiber view in STRATEGY.md. A b = 1 property
  counts only if some fiber b < D lacks it. The open target is a
  **global** arithmetic property of the full-cancellation fiber that no
  proper fiber has.

## Failed, with exact reasons

* **C2, rotations.** C1 is equivalent to the prefix congruence.
* **Concentration.** Every bound is ≥ 1 in the cycle range, so it never
  sees complete cancellation. See obstructions/concentration.
* **Swap exclusion.** Not b = 1 specific: `Exclusion.swap` gives D ∣ b,
  so every proper fiber is swap-independent.
* **Cofactor hybrid (F3).** Residue control needs e = 1.
* **Least-b search.** Brute force for t ≤ 20 only shows b ≤ 233. The
  heuristic growth 2^(0.05t) is out of reach.
* **D2 steering.** τ ≈ log_{4/3} q, at the equidistribution rate.
  The explicit R6 bound still permits distinct ancestors.

## Strongest open statements

1. Can one hypothetical bad orbit force many distinct witnesses at one scale?
2. A property P of words with D ∣ C(w) that is false for some word in
   every fiber b < D, for infinitely many (t,a). It must survive the
   3x−1 mirror test, where complete cancellation happens at b = −1.

## Delegation

* Routine work includes F1, bridging to the Merle statements, B-section
  scripts, doc maintenance and the constructive rewrite of `no_block`.
* For a direct attack prioritize the missing amplification step or a
  separator that survives the mirror test. See ASSESSMENT.md.
