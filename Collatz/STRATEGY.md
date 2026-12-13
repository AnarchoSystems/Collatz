# Strategy: play with the adversary factory

See [the current assessment](ASSESSMENT.md) for the F2 result and its converse.

**The idea.** We have a checked factory of adversaries: maps T_b with
b > 1 coprime to 6, and primitive cycles built to order. Use it like a
sandbox. Look for things adversaries can do that would seem absurd for
the actual map (b = 1). Each such behaviour helps in one of two ways.

* **Barrier.** If adversaries realize behaviour X, a proof that rules out
  X using only steps valid for every b must fail. A Collatz proof has to
  use b = 1 exactly where it excludes X. Record X and the step that would
  need b = 1.
* **Separator.** If X is provably impossible at b = 1, the impossibility
  proof names an arithmetic fact special to b = 1. Collect these. A proof
  of Collatz is a chain of such facts strong enough to exclude every bad
  component.

Always test the 3x−1 mirror (b = −1 on positive integers, the 3x+1 map on
negatives), which has cycles through 5 and 17. A separator that the mirror
passes is not sensitive to the sign of the translation. See the sign row
in the [obstruction index](../obstructions/README.md).

## What the factory can do (checked in Lean)

| Request | Theorem |
| --- | --- |
| A cycle containing any finite parity words, entirely above L, start coprime to b | `Family.periodic` |
| Prescribed prefix and every orbit value above L·b | `Family.normalized` |
| b ≡ 1 mod any M, primitive cycle with a unique minimum per lap above L | `Pump.two_insertions` |
| b ≡ r mod M, prefix, all values above L·b | `Combined.combined` (+ optional sieve) |
| One b for **every** prefix of length ⌊t/8⌋ | `Combined.uniform` (+ sieve) |
| …with at least 2^⌊t/8⌋/(5gt) distinct starts per prefix | `Combined.census`, `SieveProof.census` |
| …with at least 2^N·C(Nc, a−s−N)/(5gt) starts per prefix (blocks of c+2; exponent → cap as c → ∞) | `SieveProof.entropy` |
| Copy any cycle's residue data mod 2^(k−i)·m through k steps, from the same start | `Imitate.imitate` |
| Append an arbitrarily long even tail keeping b mod M | `Pump.pump`, `Pump.increment` |

The optional theorem `SieveProof.fraction` bounds loss relative to each
prefix's own completion count. `Capacity.relative_gap` bounds the
number of starts in the opposite direction. Both concern returns.
Neither supplies a mechanism for multiplying ordinary counterexamples.

## Separators found so far

| Fact at b = 1 | Adversary behaviour it excludes | Mirror? | Where |
| --- | --- | --- | --- |
| Every prefix at a component minimum maximizes C at its length, weight and residue mod 3^a | b=47, component minimum 5, fails at nine steps | Mirror 5 passes at all depths | [Maximal](../obstructions/ternary/MAXIMAL.md) |
| D = 1 only for the cycle 1 → 2 → 1 | — (b = 1 means D ∣ C) | — | `Invariants.unit_denominator` |
| ~~Every progression contains ancestors of every target prime to 3~~ **not a separator (computational)**: the only b > 1 defect is the class of x in ℤ/b modulo ⟨2,3⟩, which `class_run` makes invariant and which is vacuous at b = 1. For b ≤ 71 the ancestors hit exactly the compatible progressions (`scripts/basin_classes.py`). So the b = 1 statement is the b = 1 case of a uniform statement | — | passes | `Progressions.uniform_time`, `Invariants.gcd_run`, `Invariants.class_run` |
| ~~An adjacent 10 ↔ 01 swap between two returns forces t=2, a=1~~ **not a separator**: `Exclusion.swap` gives D ∣ b, so every fiber with b < D is swap-independent | — | passes | `Exclusion.swap` |

**Fiber view (2026-12-13).** For fixed t, a, the words split into fibers
by b = D/gcd(D,C). The b = 1 fiber is the set of words with D ∣ C. A
property of the b = 1 fiber is a separator only if it fails for some
other fiber b ∣ D, b < D. Closure under rotation (C4) and
swap-independence hold for **every** fiber b < D. So does the floor
x ≥ 3^(a−1)/(3D) up to the factor b. `SieveProof.fiber_count` shows that
some fiber has at least #W/τ(D) words. So size alone does not separate
the fibers either, as far as upper bounds go.

Rows that turned out to carry no new information go to the obstruction
index (for example C2 in [rotations](../obstructions/rotations/)).

## Playground ideas

* **Count.** One b carries exponentially many cycles of length t, with
  any prefix. A counting argument that ignores the size of b against 2^t
  cannot bound the number of cycles at b = 1. (Known in stronger form:
  Lagarias 1990 has k^(1−ε) cycles for infinitely many k.) How small can b be while
  the count stays exponential? The Fourier step suggests g up to
  about 2^(c√t) is tolerable (an unchecked estimate). Pushing g toward
  D is the A5 stress test and moves b toward 1.
* **Imitation.** `Imitate.imitate` copies residue data. Which forward
  statistics of the orbit of 1, or of any finite computation, can a
  cycle imitate for k steps with b ≡ 1 mod 2^k·m? Anything local and
  finite will be imitable. Find the first statistic that is not.
* **Combine requests.** Ask for several properties at once (residue of b,
  height, prefix, count, imitation, unique minimum). Every combination
  the factory refuses is a candidate separator. Every combination it
  accepts is a barrier.
* **Scale.** Adversaries need b roughly 2^t / g. Look for a property that
  depends continuously on log b / t and is absurd at log b / t → 0.

When something looks absurd, write the exact statement, test it on
b = 1, the mirror and the b = 5 components, and then file it as a
barrier, a separator or an obstruction.
