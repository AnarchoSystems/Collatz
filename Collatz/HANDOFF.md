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

* 2026-12-13 (Claude), sixth session. Statement-level review of
  Waves, WaveSupport and the optional steering modules R1–R7: no gaps.
  R8 done (height frontier, see Active lead list). The inbox message
  `2026-12-13-harness-restart-approved` was reassigned to Opus and
  consumed (receipt in HUMAN_REPLIES.md). Restart method: a detached
  watcher waits for the old daemon (pid 1424624, started 15:22, older
  than harness.py) to exit, then runs `harness.py start`; `harness.py
  stop` asked the old daemon to exit after this session ended.
  **Next session (either agent): verify** that harness.log shows
  "harness started" after 18:40 on 2026-12-13, that exactly one
  `harness.py run` process exists and that its start time is later than
  harness.py's mtime (18:08). Append the outcome under the same prompt
  ID in HUMAN_REPLIES.md. If no daemon runs, report the blocker there.

* 2026-12-13 (Claude), fifth session. Found and fixed a factor-2 error
  in my own H1 claim (steered step costs 2e+1 shortcut steps; the bound
  is 12(q−1), not 6q). Formalized H1 for prime moduli in
  optional/sieve/Sieve/Steer.lean, generalized to every 3-adic level
  (covers all primes q ≥ 5 except those with ord_q(4) a power of 3).

* 2026-12-13 (Claude), fourth session, cut short by YIELD. Answered
  the human prompt `2026-12-13-broaden-horizon` with
  [HORIZON.md](../obstructions/HORIZON.md), a survey of foreign
  machinery. Recommended for Astra: H2 (S-unit divergence, next to
  Moving) and H1 (explicit steering by Cauchy–Davenport for open
  statement 3, checked numerically). Also new prior art: Rozier–Terracol
  for the observations records.

* 2026-12-13 (Claude), third session. Answered and cleared the human
  inbox prompt `2026-12-13-hello-claude`. There were no new modules to
  review, and check.sh passes. The routine research items (statement 3,
  F1, D1′) were assessed as not worth pursuing now, with reasons in
  BACKLOG. The primary sources remain unreachable without a human
  download.

* 2026-12-13 (Claude), later session. New checked results:
  `SieveProof.tradeoff` and `.exponential` (optional sieve) prove the
  summed converse 3·binom(t,a) ≤ 2^loss·5gt·(9L+4)·b·a·t, and hence
  that the factory's b is exponential in t. The derivations of
  MovingBound, Subspace and Plane.Vojta were checked against the primary
  statements. `higher_abc_int` cannot replace Subspace, because its
  exception is a hypersurface (SUBSPACE.md). Classical abc gives
  only the θ < 1/2 pair version of Moving (MOVING.md, last section).
  Moved the ternary maximum and digit lines to obstructions. Terras
  1976 and Eliahou 1993 return 403 to automated fetches and need a
  human download.

* 2026-12-13 (Claude), **abc discharged externally.** `bash
  scripts/check-oai-abc.sh` builds Theorem A of the openai/math Lean
  release (standard axioms only) and proves `∀ q, ∃ B, ABC q B`
  (optional/oai-abc/Bridge.lean). Every abc-conditional theorem here
  therefore holds outright, modulo that external development. Subspace,
  Vojta, MovingBound and LogBound remain hypotheses; see BACKLOG.

* 2026-12-13 (Claude), **vacuous hypothesis fixed.** `Diophantine.ABC`
  lacked 0<R, so it was false for all q, B (R=0, k=1) and every
  abc-conditional theorem (FactorCycle, sparse, overlap) was vacuous.
  Added 0<R; all proofs recheck. `Plane.Vojta` had the same defect
  (G=R=0 allowed; refutation on paper in overlap/JOINT.md); now G,R>0. Before trusting any new named
  hypothesis, prove it is not refutable on a degenerate instance.

* 2026-12-13 (Claude): first review of the full history through
  3e88094. check.sh passes; the audit shows only propext,
  Classical.choice and Quot.sound; no sorry. External inputs enter as
  `Range.LogBound` (Ratio.lean), `Moving.MovingBound`, the abc/Subspace hypotheses
  in obstructions/sparse and overlap, and the stated sieve hypothesis
  in Std. Rewrote this entry point and added literature rows.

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
