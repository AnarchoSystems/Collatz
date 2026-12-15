# One 243-fold comparison per competing component (PR #202)

**Computer-assisted paper result.** No analytic inputs, and no Lean. The
submission's C certificate (checked 128-bit arithmetic) was **not run
here**. The identity and the controls below were checked here. The
comparison itself is **open**.

T is the shortcut map. Units are positive integers prime to 3.
Components use the undirected edges {x, T(x)}, so two starts lie in the
same component iff their forward orbits meet.

## Statement

Let x be the least unit of a component other than the component of 1.
There is an odd unit v with

    x ≤ v ≤ 2^19 x,   T^d(v) = T^l(x)   (d ≤ 20, l ≤ 70),
    T^k(243v) < x   for some 1 ≤ k ≤ 90.                            (1)

So v lies in x's component, and 243v lies in a component with a smaller
least unit. This covers both cycles and escape. If N is the least start
missing 1, some odd unit v in [N, 2^20 N] misses 1 while 243v reaches 1.

For odd v, T(243v) = T(729v+1). So this is the L-test of
[linear-directed-cover](linear-directed-cover.md) restricted to odd
arguments. Here a single comparison separates two ordinary paths,
whereas #195 needs a chain of implications.

## Finite lemma

Every unit x > 100000 satisfies one of the following:

* (a) it drops below x within 70 steps; or
* (b) it has a witness as in (1), without requiring v ≥ x.

Starts ≤ 100000 are checked directly. At a least unit, (a) is impossible
and (b) forces v ≥ x.

The certificate works on cells: a class mod 2^n, optionally refined by a
unit class mod 3^7. Each cell is treated as an exact progression a + bi,
beginning above 100000. For each cell the checker verifies one of:

* a strict descent; or
* the inverse word v = (2^d u − c)/3^e with u = T^l(x). The checks are
  integrality, oddness, nonzero constant mod 3 (for d > 0), the exact
  identity T^d(v) = u coefficientwise, v ≤ 2^19 x, and
  T^(d+n−l)(243v) < x.

Reported frontier counts (n, cells): (24, 39203), (34, 588721),
(35, 181764; split into units mod 2187), (46, 6289), (62, 239), (65, 10),
(70, 0). The path search uses 729v+1 = 2^d 3^(6−e) u + 1 − 3^(6−e) c. It
only proposes witnesses and carries no proof obligation.

## Sparse minimum criterion

Let B(v) = min{T^i(243v) : i ≤ 90} and H(v) = 2⌈log₂ v⌉. Keep the odd
units v with

    B(v) < m(v) := min{T^i(v) : i ≤ H(v)},   m(v) ≥ v/2^19.          (2)

Collatz is equivalent to the statement that every such v eventually
reaches a value ≤ B(v). Under convergence this is trivial. Otherwise (1)
produces a violation, because B(v) < x. The list (2) has
O(M^θ/√log M) members in any interval of length M, with
θ = H₂(1/log₂3). The argument: the log corrections through n ≈ log₂ M
steps are o(1), so at least (n−20)/log₂3 odd bits are forced, and each
word occurs at most twice. Using the retained-start estimate of
[interval-compression](interval-compression.md) improves this to
O(M^0.947).

## Controls

* **3x−1:** v = 5 cycles through 7 and 10, while 1215 is reported to
  reach 1.
* **3x+5:** 17 enters the cycle 19, 31, 49, 76, 38, with orbit minimum 7,
  while 4131 is reported to reach 1.

The cycles were checked here. Both maps violate the analogue of (2). The
identity T(243v) = T(729v+1) uses the +1 translation.

## Scope

No cycle or escape is excluded. The open input is the comparison
"v reaches B(v)" on list (2). Compare Weaver, rStation 232 §7, and
rStation 343 (affine covers using multipliers 5 and 7), both
manuscripts. See also [simultaneous-descents](simultaneous-descents.md).
