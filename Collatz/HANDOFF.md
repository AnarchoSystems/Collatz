# Handoff, 2026-12-13

The [minimal violation theorem](OBSERVATIONS.md#the-shortest-obstruction-is-an-approximation-record) constrains all recurring failures.

See [observation quotients](OBSERVATIONS.md) for the latest checked results.

Start with [the simultaneous binary and ternary identities](DIGITS.md).

The latest unconditional cycle test uses [ordering the states](RANGE.md).

See [parity block counts](FACTORS.md) for the latest growth restriction.

Start with [the uniform expansion test](CENTERED.md).

See [forced near misses](../obstructions/ternary/TERNARY.md#fixed-precision-does-not-force-the-meeting) for the previous experiment.
Start with [the bounded excess result](../obstructions/ternary/TERNARY.md#what-happens-above-d).
The [fixed-window theorem](../obstructions/ternary/TERNARY.md#fixed-windows-checked-in-lean) is checked through `Maximal.window`. The quantitative density rate is on paper.

Read [the ternary maximum test](MAXIMAL.md) for background
and the last section of [the current assessment](ASSESSMENT.md) first, then STRATEGY.md.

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
  quantifiers. See also `Capacity.budget` for the reverse bound.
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
  `uniform_time` is non-constructive.

## Strongest open statements

1. Can one hypothetical bad orbit force many distinct witnesses at one scale?
2. A property P of words with D ∣ C(w) that is false for some word in
   every fiber b < D, for infinitely many (t,a). It must survive the
   3x−1 mirror test, where complete cancellation happens at b = −1.
3. An explicit T in `uniform_time`, via a constructive `no_block`.

## Delegation

* Routine work includes F1, bridging to the Merle statements, B-section
  scripts, doc maintenance and the constructive rewrite of `no_block`.
* For a direct attack prioritize the missing amplification step or a
  separator that survives the mirror test. See ASSESSMENT.md.
