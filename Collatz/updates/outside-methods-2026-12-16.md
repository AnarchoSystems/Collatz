# Outside-methods exploration (2026-12-16)

Owner-directed, directly on main. This is a package of **paper arguments and explicitly conditional transfers**, not a proof of Collatz and not a Lean-verified collection. The strongest new lead is an independent local-move construction with two-ended arithmetic metrics, exact modular support and a Fourier bound; it extends to a restricted *expanding* subsystem.

- **Computability:** compare the freshly listed polynomial positivity undecidability result (Moosbrugger, arXiv:2612.22225) to the scalar orbit's missing expanding clock and consumed parity precision.
- **Algebraic dynamics:** cofactor and multiplier comparisons inspired by Barreira–Valls; no constant rational branch cofactor or naive fixed rational-map transfer.
- **Arithmetic local moves:** inspired by dimer condensation (Berggren–Borodin–George) and the convolution strategy in Wang's real-power discrepancy work. Adjacent swaps, integer endpoint obstruction, 2/3-adic metrics, composite-modulus behavior and joint ternary/coprime fibers.
- **Diophantine counting:** conditional deductions from Goel's 13 December S-unit / sumset claims building on Vojta; external claims not independently verified, and exact sumset premise kept explicit.
- **Dimension:** fixed-ratio IFS contrast inspired by the 14 December continued-fraction paper; fully overlapping real images can have dimension 1 even though word cylinders in the 2-adic model are sparse.

## Notes

- [Tropical simulation: the missing expanding clock](../OutsideMethods/tropical-clock.md)
- [Quantify logarithmic tropical error on arbitrary finite windows](../OutsideMethods/log-error.md)
- [No finite congruence quotient resolves every future parity guard](../OutsideMethods/finite-state-guard.md)
- [Rule out a rational branchwise constant cofactor](../OutsideMethods/rational-eigenfunction.md)
- [Signed multiplier and weak attraction of a fixed-word cycle](../OutsideMethods/cycle-multiplier.md)
- [Local two-branch swap as a correction generator](../OutsideMethods/swap-correction.md)
- [One local move cannot preserve an integer terminal state](../OutsideMethods/swap-endpoint-obstruction.md)
- [A 2-adic isometry for equal-weight correction words](../OutsideMethods/correction-metric.md)
- [Independent paired moves give a reverse 3-adic metric](../OutsideMethods/paired-ternary-metric.md)
- [Fourier mixing of independent local swaps modulo odd q](../OutsideMethods/paired-fourier.md)
- [Full multiplicative order sharpens the paired Fourier bound](../OutsideMethods/primitive-frequency.md)
- [Composite moduli expose the translation factor](../OutsideMethods/translation-coset.md)
- [Two-ended correction information and ternary support](../OutsideMethods/ternary-cylinders.md)
- [Joint sparse ternary / mixed coprime steering](../OutsideMethods/joint-modulus.md)
- [Bound the integer witness cost of independent-pair steering](../OutsideMethods/finite-steering.md)
- [A conditional rank obstruction from sumsets in narrow height bands](../OutsideMethods/low-rank-sumsets.md)
- [Subexponential S-unit counting bounds shared multiplicative dictionaries](../OutsideMethods/unit-edge-count.md)
- [Why uniform dynamical S-unit bounds do not directly apply](../OutsideMethods/rational-map-boundary.md)
- [A rational iterated-function system with an explicit sign test](../OutsideMethods/paired-ifs.md)
- [Expanding local moves; test results and next obstacle](../OutsideMethods/expanding-blocks.md)

## Assessment

The pointwise gap is still present. A hypothetical escape cannot be eliminated by ensemble mixing or a rank lower bound without a conflicting upper bound. The promising restricted problem is whether the least positive start whose first m triple blocks all lie in {110,101} must tend to infinity. The modular formulas give an unusually clean sandbox for testing a future adelic or entropy separation estimate. Do not equate this restricted problem with general Collatz. Several elementary identities are likely known in some form; full originality comparison is outstanding. No external new claim is treated as unconditional in the notes.
