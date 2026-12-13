# Handoff, 2026-12-13

For the next agent. Read STRATEGY.md and QUEUE.md (section F and the
handoff order) next.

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

* **F2, entropy A5 (frontier).** Classes of mixed 2-slots with bounded
  gaps plus a generalized `block_large` would raise A5's exponent from
  1/8 to a 2^(−o(t)) fraction of each prefix's completions (uniform
  exponent ≈ 0.747; per-prefix H₂(φ) is impossible, see QUEUE F2) while
  keeping its quantifiers. Checked: the chain lemma
  (`chain_large`), the affine slot formula (`Slots.correction_fill`)
  the class hit bound (`class_hits`), the class large-prime count
  (`class_large`), `core_abstract` and the per-class sieve
  (`class_sieve`). Next: step 2 (most completions lie in classes with
  many bounded-gap runs) and the sum over classes via `frame`.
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

1. F2 as stated in QUEUE.md.
2. A property P of words with D ∣ C(w) that is false for some word in
   every fiber b < D, for infinitely many (t,a). It must survive the
   3x−1 mirror test, where complete cancellation happens at b = −1.
3. An explicit T in `uniform_time`, via a constructive `no_block`.

## Delegation

* **Weaker models:** F1, F2 step 2 (counting classes with many runs), bridging to the Merle statements, B-section
  scripts, doc maintenance, the constructive rewrite of `no_block`.
* **Frontier reasoning:** F2 final assembly (sum of `class_sieve` over the
  pair classes of each prefix, parameters as in `Final.parameters`), and
  separator search (open statement 2).
