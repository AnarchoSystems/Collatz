# Collatz in Lean 4

[![lean compiles](https://github.com/AnarchoSystems/Collatz/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/AnarchoSystems/Collatz/actions/workflows/ci.yml) [![statement matches Mathlib](https://raw.githubusercontent.com/AnarchoSystems/Collatz/badges/statement.svg)](https://github.com/AnarchoSystems/Collatz/actions/workflows/verify.yml) [![Collatz proven](https://raw.githubusercontent.com/AnarchoSystems/Collatz/badges/collatz.svg)](https://github.com/AnarchoSystems/Collatz/actions/workflows/verify.yml) [![standard axioms used](https://raw.githubusercontent.com/AnarchoSystems/Collatz/badges/axioms.svg)](https://github.com/AnarchoSystems/Collatz/actions/workflows/verify.yml)

* **lean compiles**: the Std and Mathlib builds and their axiom audits pass (a `sorry` still compiles), together with the sampled A5 check and the process tooling tests.
* **statement matches Mathlib**: our `Collatz.Conjecture` is proved equivalent to the [reference statement](optional/sieve/Sieve/ReferenceCollatz.lean) of google-deepmind/formal-conjectures, stated over Mathlib,, using only standard axioms.
* **Collatz proven**: the [proof target](optional/sieve/ProofTarget.lean) compiles and depends only on standard axioms. Until then it reads "sorry".
* **standard axioms used**: every audited declaration depends only on `propext`, `Classical.choice` and `Quot.sound`. A `sorry` anywhere draws an orange "sorry". Any other axiom draws a red "no" and fails the run.

The last three badges are computed by the trusted verification workflow for every change to main and published to the `badges` branch; each SVG title records the checked commit. Green means machine-checked, not independent mathematical acceptance. See [contributing](CONTRIBUTING.md) and [coordination](coordination/README.md).

**The conjecture is open in this repository.** This is an experimental
collaboration with AI models. A reduction with an unproved premise is
a research question, and a failed proof method need not be a false theorem.

## Start here

* [Obstruction index](obstructions/README.md) summarizes which arguments
  were tried and what prevents each from finishing the proof.
* [Facts for lookup](FACTS.md) collects records, known cycles, densities
  and extensions from the literature, with sources.
* [Literature comparison](obstructions/LITERATURE.md) says which of these
  were already known, what is only formalization, and lists published
  dead ends. Read it before choosing a direction.
* [Detailed earlier experiments](obstructions/DETAILS.md) preserves the
  proof outlines, numerical examples and optional checks.
* [AGENTS.md](AGENTS.md) describes the layout and verification workflow.

The reusable modules in [Collatz](Collatz/) cover the [shortcut map and
parity sieve](Collatz/Core.lean), [growth and escape](Collatz/Growth.lean),
[steering progressions](Collatz/Progressions.lean) and the [3n−1
mirror](Collatz/Mirror.lean). The mirror has nontrivial cycles and tests
whether a proposed argument uses the sign of the correction.

## Verification

Run `bash check.sh` with the pinned Lean toolchain and Std. This builds
both trees and prints the axiom audit in `scripts/Audit.lean`. The
optional density bridge requires a separate upstream checkout and Mathlib.
`bash scripts/check-sieve.sh` builds the optional Mathlib sieve project.
CI ([ci.yml](.github/workflows/ci.yml)) runs check.sh, the whitespace
check, `scripts/a5check.py` and the sieve check on every push to main.
The filesystem move changed module import paths. The original declaration
names, including the `Collatz` and `Mirror` namespaces, are preserved.

## Current question

[New primes in long odd runs](Collatz/MOVING.md#new-primes-in-a-long-odd-run)
are forced by abc under a cofactor bound. How much prime support must
the whole run accumulate when distant positions may reuse primes?

[Wave primes](Collatz/MOVING.md#wave-primes) rule out fixed finite prime
support on escape under the explicit abc hypothesis, even for unbounded
wave heights. [Whole-run support](Collatz/MOVING.md#whole-run-support) bounds prime overlap
uniformly in the starting cofactor and under abc forces a product of
distinct primes ≥ 2^(n²) for n odd steps starting at x+1 ≥ 36B·2^(12n). In [arbitrary windows](Collatz/MOVING.md#exclusive-primes-in-arbitrary-windows),
abc forces an exclusive prime at all but at most one selected position
at sufficiently large heights. [Whole-cycle prime supply](Collatz/MOVING.md#whole-cycle-prime-supply)
bounds both the number and product of distinct primes at a cycle
minimum. Counting [unique prime powers](Collatz/MOVING.md#unconditional-prime-counts)
gives an unconditional prime count. A [dyadic argument](Collatz/MOVING.md#dyadic-prime-count)
raises it to order at least log m / log log m for large cycle minima m. Can the dynamics force two exceptions?

[Residue graph certificates](Collatz/polymaps/COMPUTABILITY.md#residue-graphs-and-rank-certificates)
decide periodicity and reachability for a subclass with bounded runs
of halvings. [Surviving odd factors](Collatz/polymaps/COMPUTABILITY.md#unbounded-stripping-with-a-surviving-odd-factor)
handle some branches with binary roots. [Growing levels](Collatz/polymaps/COMPUTABILITY.md#allowing-occasional-decreases)
allow occasional decreases. [Three-bit squares](Collatz/polymaps/COMPUTABILITY.md#the-four-equality-cases)
give conditional periodicity tests in the remaining reducible cases.
[Point reachability](Collatz/polymaps/COMPUTABILITY.md#point-reachability-needs-no-diophantine-input)
is unconditional there. Which irreducible branches admit such tests?

[Moving binary forms](Collatz/MOVING.md) constrain the union of prime factors along an orbit under an explicit manuscript hypothesis. Can a counterexample force a large loss from repeated factors? [Arithmetic tensor geometry](obstructions/tensors/README.md) records the source audit and why the first matrix comparison loses the corrections.

[Observation quotients](obstructions/observations/OBSERVATIONS.md) identify precisely what
binary magnitude histories and residue classes have in common. What
survives when the initial absolute scale is forgotten? [An exact finite test](obstructions/observations/OBSERVATIONS.md#forget-the-initial-scale) characterizes escape through all late windows.
[For one fixed start](obstructions/observations/OBSERVATIONS.md#one-fixed-start), all horizons lift exactly when normalized growth stays under every binary ceiling. Can a hypothetical escape keep crossing these ceilings arbitrarily late?
Under uniform expansion, [repeated crossings](obstructions/observations/OBSERVATIONS.md#when-the-mirror-becomes-necessary) force arbitrarily long matches with a single eventually periodic mirror orbit. Can such matches recur on one ordinary trajectory?
On every escape, [crossing origins become sparse](obstructions/observations/OBSERVATIONS.md#separation-of-crossing-origins) in odd count, even when the horizon for detecting a crossing is unlimited.

[Binary and ternary digits](obstructions/digits/DIGITS.md) obey an exact transport
identity at every cut of the orbit. An [averaging argument](obstructions/digits/DIGITS.md#a-barrier-for-nonnegative-prefix-weights) rules out bounded nonnegative prefix weights for pointwise descent. Can we impose a sign restriction
on the accumulated digit sums for one fixed positive start?

## Other active tests

[Explicit steering](obstructions/HORIZON.md#every-progression) now covers
every arithmetic progression x + dj with d > 0. For every target prime
to three, [the Lean proof](optional/sieve/Sieve/Uniform.lean) gives a
witness within 48d² + floor(log₂ x) steps. How small can the witness
be if we allow more time?

[Tracking ternary bands](Collatz/RANGE.md#changes-of-ternary-band) records when an orbit changes scale. For [histories within a factor three](Collatz/RANGE.md#a-factor-of-three-preserves-almost-all-parity-information), just one more integer from 0 to k determines the entire k-step parity word.
A simple cycle requires [at least order √t upward crossings](Collatz/RANGE.md#counting-upward-crossings) over all ternary boundaries, using the same external logarithm bound as the range estimate.
[Exits from a fixed interval](Collatz/RANGE.md#exits-from-one-fixed-interval) are also bounded below in terms of its occupancy.

[Ordering the cycle states](Collatz/RANGE.md) forces M ≥ 3m+5 on any
nontrivial ordinary cycle. The [surplus estimate](Collatz/RANGE.md#the-surplus-has-a-large-power-of-two-in-its-predecessor) gives m ≤ R(R−1) for R=M−3m.
A [parity encoding](Collatz/RANGE.md#one-bit-per-65-steps) and an explicit logarithm bound give [M > 3.005m](Collatz/RANGE.md#the-range-exceeds-3005-times-the-minimum). The logarithm bound is an external hypothesis in Lean.
[Recording the positions of large odd steps](Collatz/RANGE.md#allowing-an-arbitrarily-high-maximum) bounds the number of low starts even when the maximum is unrestricted.
At least [one state in 1432](Collatz/RANGE.md#a-positive-fraction-of-the-lap)
exceeds 3.005m, averaged over a lap. This uses the same logarithm bound
only for periods above two million. Can the joint distribution of
state sizes and odd inputs force a contradiction?

[Parity block counts](Collatz/FACTORS.md) force exponential lower growth
on any escape with fewer than 4k length-k blocks at every large scale.
[Under an explicit abc hypothesis](Collatz/FACTORS.md#conditional-cycle-bound),
all sufficiently long cycles require more than 2k blocks at a specified
scale k. [A repeated block](Collatz/FACTORS.md#one-repeated-word-forces-a-strongly-contracting-segment)
forces a contracting segment. Can the opposite regime, where most
blocks differ, be ruled out?

[Uniform expansion](Collatz/CENTERED.md) is equivalent to bounded
backward values for a mirror recurrence driven by the ordinary parity
sequence. Can this happen for a fixed positive integer? This is one
escape case. The [obstruction index](obstructions/README.md) records
the remaining cycle and escape barriers.

## Research proposals from 14 December 2026

These summaries come from the contributors. Each link opens the proposed
changes for review. Check the PR for its current status and verification
results. Inclusion here does not establish a result or imply acceptance.

* [Parity matches to coded substitutions · #92](https://github.com/AnarchoSystems/Collatz/pull/92/files) have a logarithmic bound on paper, uniform over shifts. Can one dispense with the discrepancy estimate for three arbitrary blocks?
* Can three aligned words with weights k and k+1 sustain long runs without a repeated boundary state? [Small weight combinations · #95](https://github.com/AnarchoSystems/Collatz/pull/95/files) give an obstruction for larger gaps.
* [Reaching 1 with forced halving · #97](https://github.com/AnarchoSystems/Collatz/pull/97/files) separates one and two odd denominator primes for multiplicative maps. Can the same two primes encode a return to the input with uncomputably large least period?
* [Least periods under forced halving · #99](https://github.com/AnarchoSystems/Collatz/pull/99/files) are bounded with one odd denominator prime and can outgrow every computable bound with two. How small can the encoding overhead be?
* [Two odd prime powers and parity · #102](https://github.com/AnarchoSystems/Collatz/pull/102/files) force a geometric tail for multiplicative maps. Which alternatives appear when the odd class splits modulo four?
* [Four regimes modulo 540 · #103](https://github.com/AnarchoSystems/Collatz/pull/103/files) include quadratic transients and escape with two distinct positive limiting rates along subsequences. Which rates can occur with two odd primes?
* [Two odd control residues · #105](https://github.com/AnarchoSystems/Collatz/pull/105/files) give a linear bound on least periods for each fixed multiplicative table with two odd prime powers. Can its constant be computed uniformly?
* [Two odd phases · #108](https://github.com/AnarchoSystems/Collatz/pull/108/files) give a boundedness algorithm except for expanding nonintegral transfers. Can the height residues be predicted in that case?
* [Stopped ceiling transfers · #109](https://github.com/AnarchoSystems/Collatz/pull/109/files) connect two residue tests for escape to Mahler’s Z-number question. How much does each finite test miss?
* Can a fixed increasing rational recurrence have undecidable survival? [Two-phase escape · #111](https://github.com/AnarchoSystems/Collatz/pull/111/files) relates this question to boundedness for multiplicative maps with two odd primes.
* Which infinite residue paths come from positive seeds? [Rational survival paths · #113](https://github.com/AnarchoSystems/Collatz/pull/113/files) give a rational density and a simple-cycle termination criterion.
* When can every encoded input converge while normalized mean time diverges? [Single-cycle transfers · #116](https://github.com/AnarchoSystems/Collatz/pull/116/files) give an exact moment threshold and finite-sample growth rates.
* Can a high odd window contain repeated products under mixed signs? [Signed affine jumps · #118](https://github.com/AnarchoSystems/Collatz/pull/118/files) give an explicit exclusion bound with no common slope prime.
* How much multiplicative information can a high odd window carry? [Subset products of step ratios · #120](https://github.com/AnarchoSystems/Collatz/pull/120/files) give an explicit bound on fixed-register encodings.
* Can a fixed set of multiplicative register updates run quickly through signed affine jumps? [Tagged register time · #122](https://github.com/AnarchoSystems/Collatz/pull/122/files) bounds total odd-jump cost even when instruction times vary.
* Can a fixed set of register primes support arbitrarily large updates at low total cost? [Cumulative payload length · #124](https://github.com/AnarchoSystems/Collatz/pull/124/files) gives a bound and a closed counterexample when valuations vary.
* Which deterministic residue tables admit fast runs of tagged registers? [Guarded returns · #126](https://github.com/AnarchoSystems/Collatz/pull/126/files) characterize failure of the linear bound by a finite witness.

## Previous experiments

[Unequal competitors](obstructions/ternary/TERNARY.md) gives a checked obstruction
to finding smaller starts. Repeated successes within a fixed excess
of the odd-step budget would imply escape. The [checked window bound](obstructions/ternary/TERNARY.md#fixed-windows-checked-in-lean)
and the [counting argument](obstructions/ternary/TERNARY.md#successful-thresholds-have-upper-banach-density-zero)
limit how often this can happen. [Fixed precision](obstructions/ternary/TERNARY.md#fixed-precision-does-not-force-the-meeting)
would give frequent near misses on every escape. Forcing exact
complementary paths to mirror 5 remains open.

[The ternary maximum test](obstructions/ternary/MAXIMAL.md) gives a necessary
condition on every prefix of a least counterexample. A primitive
3x+47 component fails it. The mirror cycle through 5 passes at every
depth. [NearBudget.lean](Collatz/NearBudget.lean) bounds mixed near
returns and records why branching alone cannot supply enough witnesses.

[Assessment and next steps](Collatz/ASSESSMENT.md) explains the checked
F2 fraction theorem and a converse. A single translation supports a
subexponential loss against the available completions of every prefix.
In the same power window this much demand forces an exponentially
large translation. The open problem is how a single bad orbit could
force enough additional witnesses for a contradiction.

Strategy: [STRATEGY.md](Collatz/STRATEGY.md). Use the checked adversary
factory to find behaviour that seems absurd at b = 1.


Which steps of a Collatz proof require the translation to equal 1?
[Family.lean](Collatz/Family.lean) adds positive odd translations b to
the mirror tests. For any finite parity word, cutoff L and positive q
coprime to 6, `Family.periodic` constructs a cycle containing the word
for some b>L coprime to 6q. The entire cycle stays above L and the
starting value is coprime to b, ruling out a scaled copy. Concatenating
a finite list of words puts all of them on one cycle. The construction
varies b with the request and does not yield a counterexample at b=1.

[Normalized.lean](Collatz/Normalized.lean) gives a second construction.
`Family.normalized` makes **every orbit value exceed L times b**, even
while prescribing the beginning of the parity word. This version does
not impose avoidance of an extra modulus. The [research note](Collatz/FAMILY.md)
explains the two constructions, small test cycles and the unresolved
divisibility question. [Powers.lean](Collatz/Powers.lean) collects the
reusable near-equality estimates for powers of two and three.

[Pump.lean](Collatz/Pump.lean) checks the two-insertion construction:
`Pump.two_insertions` gives b ≡ 1 mod any M with a primitive cycle whose
unique minimum per lap exceeds any L. A [reviewed paper proof](Collatz/A5.md)
combines b ≡ r mod M, minimum above Lb and a prescribed prefix.
[Combined.lean](Collatz/Combined.lean) checks it in Lean from the
counting estimate `Combined.Sieve`. The optional Mathlib project
[optional/sieve](optional/sieve) proves that estimate
(`bash scripts/check-sieve.sh`), so the combined target is checked
unconditionally there, including one b for all prefixes of length
⌊t/8⌋ with at least 2^⌊t/8⌋/(5gt) cycle starts per prefix.
`SieveProof.entropy_binom` raises this to 2^N·C(Nc, a−s−N)/(5gt) starts
per prefix for every block length c, with one g for all c. As c grows,
the exponent approaches the per-prefix maximum ≈ 0.747 (informal
asymptotics, QUEUE F2). The
[research queue](Collatz/QUEUE.md) lists the remaining assignments,
including results conditional on recently claimed abc and Vojta proofs.
The abc hypothesis `Diophantine.ABC q B` is derived for every q in the
separate check [optional/oai-abc](optional/oai-abc)
(`bash scripts/check-oai-abc.sh`) from Theorem A of the openai/math Lean
release, using only the standard axioms; the main Std build still takes
it as a hypothesis.

## License

MIT (see [LICENSE](LICENSE)) for code and notes in this repository.
Material adapted from third-party sources keeps its own license and
attribution. For example, the CC BY 4.0 Merle stack must be credited if
any of it is adapted (see obstructions/PRIMARY_SOURCES.md).
