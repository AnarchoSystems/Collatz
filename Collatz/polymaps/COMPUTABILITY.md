# Residue-polynomial maps as a computational model

R11 (Claude Opus, 2026-12-13), prompt `2026-12-13-computability-perspective`.
Companion to [POLYMAPS.md](POLYMAPS.md). Lean: [Polymaps.lean](Polymaps.lean),
[Decide.lean](Decide.lean) (Std only, audited).

Labels: **known** (with source), **folklore** (standard, no single source),
**new** (not found in the sources below), **informal** (paper argument
only), **Lean** (checked), **computational** (numerical evidence only).

## The model

A map T(mk + r) = P_r(k), with P_r integer valued and nonnegative on ℕ, is a
machine with one unbounded register x. The residue r = x mod m is the
instruction, and P_r performs the update and selects the next
instruction implicitly, through the residue of the result. Affine P_r
give exactly the generalized Collatz functions (Conway's "periodically
linear" maps, Kohl's RCWA maps restricted to ℕ). Kurtz–Simon's rational
a_i x + b_i is the polynomial a_i m·k + (a_i i + b_i) in k. So **every
hardness result for affine maps holds verbatim for polynomial maps**.

Problems. For a fixed map T and inputs x, y:

| Problem | Meaning | Upper bound for any computable T |
| --- | --- | --- |
| REACH(x, y) | y occurs in the orbit of x | Σ₁ |
| PER(x) | the orbit of x is eventually periodic | Σ₁ |
| DIV(x) | the orbit of x tends to infinity | Π₁, since DIV = ¬PER |
| BOUNDED(x) | the orbit of x is bounded | Σ₁, since BOUNDED = PER |

For a map on ℕ, a non-periodic orbit is injective, so it visits each
value at most once and tends to ∞. Hence BOUNDED, PER and ¬DIV coincide
for every map on ℕ (folklore; the direction "periodic ⇒ not → ∞" is
`periodic_not_escape`). Uniform problems over a class of maps take the
map as input:

| Problem | Upper bound |
| --- | --- |
| TOT: every x reaches 1 (or a given cycle) | Π₂ |
| ALLPER: every orbit is eventually periodic | Π₂ |
| ∃DIV: some orbit diverges | Σ₂ |
| FINCYC: finitely many cycles | Σ₂ (∃N ∀y > N, y not periodic) |
| NEWCYC: a cycle other than a listed one | Σ₁ |

The upper bounds are folklore and need only that one step is
computable.

## What is known (lower bounds)

All of these are for affine branches, hence also for polynomial ones.

* **Conway 1972** (known; Lagarias bibliography I, item 43): for every
  partial recursive f there is a multiplicative map g(n) = a_j n
  (n ≡ j mod N) such that the first power of 2 in the orbit of 2ⁿ is
  2^f(n). REACH to the set of powers of 2 is therefore undecidable. With
  a universal f, one **fixed** map has a Σ₁-complete reachability
  problem. Conway 1987 (FRACTRAN) gives an explicit universal program.
* **Kaščák 1992** (known; bibliography I, item 91): a universal
  "one-state linear operator algorithm" with modulus 396, a fixed affine
  residue map with halting states.
* **Burckel 1994** (known; item 30): undecidability, for periodically
  linear f : ℤ → ℤ, of "f^(k)(1) = 0 for some k" and of "every n reaches 0".
* **Kurtz–Simon 2007** (known; bibliography II, item 52; conference
  version without full proofs): TOT for generalized Collatz functions is
  **Π₂-complete**. Endrullis–Grabmayer–Hendriks 2009 (arXiv 0903.4366)
  prove that FRACTRAN halting on all inputs is Π₂-complete.
* **Lehtonen 2008** (known; item 57): undecidable reachability of 1 for
  x ↦ 3x + t on odd x, with t ∈ [−9, 9] chosen by a **recursive
  partition**, which is not a residue condition. Also a recursive
  bijection of ℕ for which membership in a finite cycle is undecidable.
* **Michel 1993** (known; item 128): small busy-beaver Turing machines
  halt iff Collatz-like maps (e.g. g(3m) = 5m+6, g(3m+1) = 5m+9) halt.
  Fixed small maps already encode open problems, with no universality
  claim.
* **Interval pieces instead of residues.** Ben-Amram (STACS 2013;
  Computability 4, 2015): mortality of integer piecewise affine maps is
  PSPACE-complete in dimension 1 and Π₂-complete from dimension 2 (abstract
  only). Kurganskyy–Potapov (arXiv 1510.04121): point-to-point reachability
  for one-dimensional rational interval maps is open, even with two
  intervals. *Residue pieces make one register enough for universality,
  whereas interval pieces need two dimensions.*
* **Definability.** Dhiman–Pandey (arXiv 2602.06066, 2026 preprint, not
  checked): for x/2 and (qx+d)/2 with q+d a power of 2, the reachability
  relation is not definable in Büchi arithmetic. They state that this
  is not an undecidability result.
* **Carelli 2026** (ICALP; arXiv 2605.15094): termination of one-variable
  linear-constraint loops is decidable if a reachability conjecture for
  weak affine Collatz maps holds. The conjecture is proved for modulus 2.

**Consequence (folklore, informal).** For the class of all
residue-polynomial maps, the uniform problems TOT and ALLPER are
Π₂-complete, as for affine maps. Allowing degree ≥ 2 does not raise the
arithmetical complexity, because the upper bounds above hold for every
computable step. For a fixed map, PER can be Σ₁-complete. To see this,
add to a universal Minsky machine a step-counter register that
increments every step and send the halting configuration to a fixed
point, then apply Conway's encoding. Non-halting orbits are then
injective. This construction is informal and was not checked in a source.

## Where decidability comes from

The classification below distinguishes a **semantic dichotomy** (every
orbit is periodic or tends to ∞) from an **effective decision**
(an algorithm says which). By the remark above the semantic dichotomy
holds for every map on ℕ. The content lies in the effective part.

### Growth classes (folklore)

1. **Eventually expanding.** Suppose T(x) > x for all x > N, for
   instance when every branch has degree ≥ 2 with positive leading
   coefficient, or is affine with slope > 1 in x. Then every cycle lies in
   [0, N], and an orbit either enters a cycle below N or increases
   monotonically. PER, REACH and the uniform problems are decidable,
   since N is computable from the coefficients.
2. **Eventually contracting.** If T(x) < x for x > N, every orbit enters
   [0, N]: ALLPER holds and every question is a finite computation.
3. **Mixed growth.** Already undecidable for affine branches (Conway's
   maps mix multiplication and division).

The boundary inside class 3 is open. Conway's encoding needs *linear*
expanding branches (multiplication by a prime raises one exponent by 1).
If every expanding branch has degree ≥ 2, the affine contractions only
subtract constants from exponents, and squaring doubles all exponents at
once. **Question Q1 (new formulation):** is PER decidable for every map
whose expanding branches all have degree ≥ 2? No construction of a
universal map of this kind, and no decision procedure, is known to us.
Evidence from the quadratic sweep in POLYMAPS.md (computational): in
119 maps with T(2k) = k and quadratic T(2k+1), at least 97% of starts
below 3000 exceed 10⁸⁰ within 4000 steps. The slowest orbits are exactly
analyzable. In a = (4,1,0), i.e. T(2k+1) = k(4k+1), the odd points
2^j + 1 map to 2^(j+1) + 1 after j − 1 halvings, because
P(2^(j−1)) = 2^(j−1)(2^(j+1)+1). These orbits provably diverge, but only
with log x ≈ √(2t). This is an infinite family of divergent orbits
outside the chain class, each certified by a one-line identity (informal,
new as an example).

### The divisor-chain class (Lean)

T(2k) = k and T(x) = x·h(x) for odd x. The odd points of every orbit
are exactly the terms of the chain c ↦ c·oddPart(h(c)) started at
oddPart(x) (`orbit_shape`, `odd_point_chain`, `chain_visited`). The orbit
is eventually periodic iff some chain term has h(c) a power of two
(`periodic_iff_chain`).

| h | Semantic | Effective | Status |
| --- | --- | --- | --- |
| any function with h ≥ 1 | dichotomy (`dichotomy`) | none in general | Lean |
| computable, values in {2, 3} | dichotomy | **PER is as hard as halting**: `halting_reduction` gives, for any step predicate `halts n i`, an explicit computable h such that the orbit of 6n+1 is periodic iff ∃i, halts n i | Lean; same style as Lehtonen 2008 |
| S = {odd y : h(y) = 2^e} bounded by a known M | dichotomy | **decidable**: `decideBounded h M` with `decide_correct`, following the chain while it stays ≤ M | Lean |
| x(x²+7)/8 | five cycles | decided with M = 181 (`rn_decidable`, under `RamanujanNagell`) | Lean, conditional on a theorem |
| integer-valued polynomial with ≥ 2 distinct roots | finitely many cycles | decidable, with M computable from h | informal: N·h(y) = N·2^e has bounded greatest prime factor, and effective lower bounds for P(f(y)) (Kotov 1973; Shorey–Tijdeman, *Exponential Diophantine Equations*, ch. 7) bound y. *Secondary sources, not reread.* |
| c·(y−a)^n/N, e.g. linear (x+1)/2 | infinitely many cycles possible | open in general. The triangular map is decided by `tri_classification` under `BugeaudShorey`; one-step preimages of S lead to generalized Ramanujan–Nagell families X² + D_v = 2^n | Lean for the instance |

The second row is the precise sense in which **the chain invariant
restricts behaviour but not computational power**. Decidability needs
arithmetic input on h, namely finiteness or explicit description of
its power-of-two values. Polynomials supply this (Baker theory) when they
have two distinct roots. In this class the set of bounded starts is
{x : oddPart(x) ∈ F} with F finite, and it is computable from h. The
resulting reachability sets are therefore decidable, unlike those of
universal maps (informal).

### One odd letter (folklore)

For any polynomial odd branch F with N·F ∈ ℤ[x], a cycle with one odd
element y satisfies y ∣ N·F(0). Such cycles are therefore finite in
number and computable when F(0) ≠ 0. For 3x+1 this gives y ∣ 1.

## Proposed bounded investigations

1. **Q1, superlinear expansion.** Try to embed a 2-counter machine in a
   map whose expanding branches are quadratic. Candidate encodings are
   exponent vectors under squaring, or base-2 digit strings read by
   halving and written by P. Otherwise find an invariant (a growth
   or valuation potential) that forces eventual monotonicity. Start
   with T(2k) = k, T(2k+1) = P(k). Test: the 2^j+1 family above and the
   sweep's slowest orbits.
2. **Single-root chain maps.** For linear h and h = c(y−a)^n/N, state
   the preimage equations and decide which instances follow from
   Bugeaud–Shorey or Ljunggren–Nagell type theorems. Each solved family is
   a Lean instance of `decide_correct` or of `tri_classification`.
3. **Prime modulus p** (POLYMAPS item 2): T(pk) = k, T(x) = x·h_r(x).
   The same chain on p-free parts, and Decide.lean generalizes. Locate
   where Conway's undecidability enters, namely contractions by primes
   other than the modulus.
4. **Fixed-map hardness in Lean.** Formalize the counter-register
   argument to obtain a fixed residue-affine map whose PER encodes a
   given machine, at least for Minsky machines given as data. Long, but
   it would make the hardness side of the table checked.
