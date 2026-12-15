# Residue-polynomial maps as a computational model

R11 (Claude Opus, 2026-12-13).
Companion to [POLYMAPS.md](POLYMAPS.md). Lean: [Polymaps.lean](Polymaps.lean),
[Decide.lean](Decide.lean), [Universal.lean](Universal.lean), [Linear.lean](Linear.lean) (Std only, audited).

Labels: **known** (with source), **folklore** (standard, no single source),
**new** (not found in the sources below), **informal** (paper argument
only), **Lean** (checked), **computational** (numerical evidence only).

The [quadratic reader](READER.md) addresses binary input length in fixed-map simulations.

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
residue-polynomial maps, TOT is Π₂-complete, as for affine maps
(Kurtz–Simon). ALLPER is in Π₂; we have not checked a hardness proof for
it, since the Kurtz–Simon reduction controls reaching 1, not cycling
elsewhere. Allowing degree ≥ 2 does not raise the arithmetical
complexity, because the upper bounds above hold for every computable
step. For a fixed map, PER can be Σ₁-complete, already with only quadratic
expanding branches: `Universal.per_iff` (Lean, R17) shows that the orbit
of enc(c) is eventually periodic iff the two-counter run from c is
eventually periodic, i.e. halts or loops. No step-counter register is
needed, because a non-periodic run visits infinitely many configurations
and enc is injective. That eventual periodicity of two-counter runs is
undecidable is standard (folklore, not formalized): simulate a Turing
machine that also writes a step count on its tape, so that every
non-halting run is unbounded.

For binary inputs see [fixed-map PSPACE completeness and a sparse encoding barrier](FIXED_SPACE.md).

[Variable gaps between register visits](VARIABLE_GAPS.md) bounds visit density on escape and elapsed odd jumps for a logarithmic gap rule.

## Where decidability comes from

The classification below distinguishes a **semantic dichotomy** (every
orbit is periodic or tends to ∞) from an **effective decision**
(an algorithm says which). By the remark above the semantic dichotomy
holds for every map on ℕ. The content lies in the effective part.

[Shifted register visits](REGISTER_CLASSES.md) gives finite counts on distinct orbit windows and cycles.

### Growth classes (folklore)

[Least periods](PeriodThreshold.md) give an explicit bound and linear
bounded-orbit transients for one odd denominator prime under forced
halving. Two suffice for a fixed multiplicative map with a period
maximum eventually exceeding every computable function.

[Four maps modulo 540](ModFour.md) use the residue modulo four to
reverse a transfer between two prime exponents. Starts 9^n give
least period 2n+2, transient n²+3n, stretched exponential escape or
exponential escape with a full interval of limiting rates.
See [one doubling loop](DOUBLING.md) for exact periods, transients and escape rates.

1. **Eventually expanding.** Suppose T(x) > x for all x > N, for
   instance when every branch has degree ≥ 2 with positive leading
   coefficient, or is affine with slope > 1 in x. Then every cycle lies in
   [0, N], and an orbit either enters a cycle below N or increases
   monotonically. PER, REACH and the uniform problems are decidable,
   since N is computable from the coefficients.
2. **Eventually contracting.** If T(x) < x for x > N, every orbit enters
   [0, N]: ALLPER holds and every question is a finite computation.
3. **Mixed growth.** Already undecidable for affine branches (Conway's
   maps mix multiplication and division). Conway's encoding uses
   *linear* expansion (multiplication by a prime raises one exponent by 1).
   This raises question Q1: does requiring every expanding branch to be
   superlinear restore decidability?

**Superlinear expansion does not prevent universality (Lean, new as far as
we found).** Q1 asked whether PER or REACH become decidable once every
expanding branch has degree ≥ 2. The answer is no. [Universal.lean](Universal.lean)
simulates any two-counter machine with states q < Q by a residue map modulo
36Q. Every expanding branch is quadratic, and the remaining branches are
x ↦ x/2 (even x), x ↦ x/3 (odd multiples of 3) and the identity (halt
instructions and unused classes). A configuration is encoded as

    enc(q, a, b) = 6q + 1 + 6Q·2^a·3^b,

which is coprime to 6. With k = x/6Q = 2^a 3^b, an increment of a is the
branch x ↦ k·(12Q·k + 6q'+1) = 2^a3^b·enc(q', a+1, b). A decrement
uses 3Q·k = 6Q·2^(a−1)3^b. The contraction branches then remove exactly
the cofactor 2^a3^b, because the new encoding is coprime to 6. The
instruction (x mod 6Q)/6 and the zero tests k mod 2 and k mod 3 depend
only on x mod 36Q, and on each class k is affine in the class index
(`k_affine`, `class_data`). Checked: `simulate` (the orbit of enc(c)
passes through enc(run n c) for every n) and `halts_iff_fixed` (the
machine reaches `halt` iff the orbit reaches a fixed point of T, with no
self-jumps on zero tests). Two-counter machines are universal (Minsky
1967), so REACH to the fixed-point set is Σ₁-complete for a fixed map
of this form.

The quadratic branch is an affine expansion multiplied by a cofactor that
the contractions can strip. So degree ≥ 2 changes growth heuristics, not
computational power. The heuristic "almost all orbits escape" (sweep
below) holds for the generic start. Universality lives on the thin set
of encodings.

**Refined question Q1′.** If the only size-decreasing step is halving,
[the quadratic simulation](ONE_PRIME_INCREMENTS.md) gives universality
on paper. It uses other primes in the denominators of the expanding
polynomials in x. Universality with denominators restricted to powers of
one prime remains open here, as does the single expanding polynomial
question. The construction above uses two independent contraction
primes, one per counter. Evidence (computational): in 119 maps with T(2k) = k and quadratic T(2k+1),
at least 97% of starts below 3000 exceed 10⁸⁰ within 4000 steps. The
slowest orbits are exactly analyzable. In a = (4,1,0), i.e.
T(2k+1) = k(4k+1), the odd points 2^j + 1 map to 2^(j+1) + 1 after j − 1
halvings, because P(2^(j−1)) = 2^(j−1)(2^(j+1)+1). These orbits provably
diverge, with log x ≈ √(2t). The same cofactor mechanism here gives a
one-counter machine (informal).

For [reaching 1 under forced halving](TwoPrimeTarget.md), two odd
denominator primes suffice for undecidability in a fixed multiplicative
map. The control state is read from the odd value modulo a power of two.

See [runtime and least period](TIMED_CYCLES.md) for a fixed multiplicative counterexample to extending the one-prime certificate.

See [one shifted register](SHIFTED_GAP.md) for a quadratic time lower bound under the ordinary rule.

[Linear least periods](LinearPeriod.md) treats forced halving modulo
4p^a q^b. The period spectrum is ultimately periodic on paper. The
finite exceptional periods are not computed uniformly.

[Boundedness from two odd phases](TwoPhase.md) treats multiplicative
tables modulo 4p^a q^b with forced halving. The algorithm excludes
only expanding nonintegral round-trip ratios.

[Parity and two odd prime powers](ParityStrips.md) suffice for a
uniform bound on geometric tail periods under forced halving when
there is no further residue information.

[A stopped 3/2 ceiling recurrence](CeilingTransfer.md) realizes a
nonintegral expansion with two odd phases. Two masks give necessary
and sufficient tests respectively for a prescribed Z-number integer part.

### One contraction prime

Conway's universality needs at least two primes in the denominators, and
so does `Universal.lean`, one per counter. With a single prime p the
classification splits.

* **Multiplicative branches** x ↦ (a_r / p^(j_r))·x, with integers a_r.
  Write x = p^e·u with p ∤ u. Then u only gets multiplied by the p-free
  parts of the a_r, so u is a divisibility chain, as in the chain class.
  Its residue u mod M (M the p-free part of the modulus, enlarged to see
  every exponent up to the modulus) evolves deterministically. Exponents
  of primes q ≠ p never decrease, so the information "v_q(u) ≥ s" is
  monotone. The branch depends only on (u mod M, min(e, s), e mod ord(p)),
  where ord(p) is the order of p modulo the p-free part of the modulus, and
  e moves by bounded amounts known to the control. The orbit is therefore the run of a **deterministic
  one-counter machine** with counter e. Such a run either revisits a
  configuration with e ≤ s (periodic), or eventually keeps e > s. In the
  latter case the control becomes periodic with drift δ ≥ 0 per period,
  and δ = 0 gives periodicity while δ > 0 gives e → ∞. Simulation decides
  which case occurs. The orbit of x is eventually periodic iff the run is
  periodic and its cycle multiplies u by 1. **PER, DIV and REACH are
  decidable** in this class (informal; standard one-counter argument,
  likely folklore for FRACTRAN with one denominator prime; no source found).
  **Lean (PER, DIV and REACH): `Collatz/polymaps/OnePrime.lean`.** The checked
  version uses a certificate instead of the control automaton: a
  multiplicative recurrence x_(t+P) = λ·x_t with λ·x_(t+i) ≡ x_(t+i)
  (mod m) for i < P. Such a certificate forces x_(t+nP+i) = λ^n·x_(t+i),
  so λ = 1 means periodic and λ ≥ 2 means unbounded (`search_correct`,
  valid for every map commuting with class-preserving multiplications).
  Every orbit in the class has a certificate (`cert_complete`): take times
  at which e is minimal on the future and pigeonhole on
  (u mod m, e if e < s, else s + (e − s) mod o), where p^(s+o) ≡ p^s
  (mod m). `decidable_mulMap`: the Bool search over (t, P) terminates on
  every positive start and its answers are correct. Hypotheses: a_r > 0,
  p^(j_r) | a_r·x on class r, and p prime-like (p ∤ u, p ∤ v ⇒ p ∤ uv).
  REACH (`decidable_mulMap_reach`): with a certificate, y is hit iff it
  is among the first t + P points or y = λ^k·x_(t+i) with k ≤ y.
* **Affine branches** (additive constants allowed). This class contains
  3x+1 and all modulus-2 maps. We know of neither a universal example nor
  a decision procedure. Carelli 2026 proves his reachability conjecture
  for modulus 2 only, for a restricted target. The additive constant is
  exactly what breaks the chain on u. This marks the boundary between
  the decidable multiplicative class and the open one.
  Literature check (Claude, 2026-12-13, web search): no universality or
  decidability result was found for affine maps whose modulus is a power
  of one prime. Kurtz–Simon and Conway use several primes. De Mol 2008
  goes the other way (Collatz-like maps simulated by tag systems). Kohl's
  RCWA papers treat conjugacy and wildness, not this question. Informal
  reason the cofactor tricks fail here: modulo p^K the residue shows only
  the lowest K base-p digits. Information stored multiplicatively by other
  primes can be written but not read, and information stored in the
  digits is accessible only at the low end, like a single stack. Any
  universal construction must use carries from the additive constants,
  as 3x+1 does.
* **Polynomial branches.** The cofactor trick of `Universal.lean` with
  one prime simulates one counter (the 2^j+1 family is an example).
  Q1′ asks whether two counters can be simulated.

**Single-step no-go (informal, new as far as we found).** Let a state
family be x = f(X_1, …, X_s) with f a nonconstant polynomial and
X_j = q_j^(a_j). Let one branch with squarefree P of degree d ≥ 2 send
x to (garbage)·(next state), where the next state is f∘σ (σ rescales
the variables, e.g. X_1 ↦ 2X_1), identically in the X_j. With
K = (f − r)/m this means P(K) = c·M·f∘σ, with M a monomial. Over Q̄ the
factors K − θ_i of P(K) all have degree n = deg f and differ pairwise by
nonzero constants. So no variable divides two of them. If X divides
F_1 and Y divides F_2, setting Y = 0 gives F_1(X, 0) = θ_2 − θ_1 ≠ 0,
which is impossible because X divides F_1. Hence M lies in a single
factor F_1 = M·g_1, and comparing degrees gives
deg M = (d−1)n ≤ n − deg g_1, which forces **d = 2, g_1 constant and
K = θ_1 + c·M**. The state therefore depends on the exponents only
through the monomial M. With one contraction prime p the garbage must
be a power of p, so M records only one integer combination of the
exponents: one counter. With two primes, M = 2^a·3^b separates a and b,
which is exactly why Universal.lean works. Limits: this covers
transitions made of one polynomial step plus stripping, and
polynomial-in-powers encodings.

**Multi-step extension (informal, Claude, R12).** Let a transition pass
through intermediate states f_0 = f, f_1, …, f_k = f∘σ (up to a
constant), each a polynomial in the X_j, where step i applies a
squarefree branch P_i of degree d_i ≥ 2 to K_i = (f_(i−1) − r_i)/m_i
and strips a monomial M_i: P_i(K_i) = c_i·M_i·f_i, identically in the
X_j, with branch choices independent of the counters. The argument
above, applied to step i, puts M_i inside one factor K_i − θ of P_i(K_i).
So deg M_i ≤ deg f_(i−1) and deg f_i = d_i·deg f_(i−1) − deg M_i ≥
(d_i − 1)·deg f_(i−1) ≥ deg f_(i−1). Since f_k has the degree of f_0,
equality holds at every step: d_i = 2 and K_i = θ_i + c·M_i. Then
every intermediate state, f in particular, has the form A + B·M for one
monomial M, and with one prime p every monomial is p raised to one linear
form in the exponents. **Uniform transitions of any length through
nonlinear squarefree branches therefore carry one counter.** Escapes from
the argument: affine branches (d_i = 1, where the degree can drop, as in
3x+1 itself), repeated roots (P = (K − θ)^e·Q; closed for single steps
below, open inside multi-step transitions), stripping amounts that
are not monomials in the X_j (v_p of a value that depends on the counters
non-linearly), branch choices that depend on the counters inside the
transition, and encodings that are not polynomial in powers (e.g.
iterated polynomial values). Q1′ stays open through these escapes.

**Repeated roots, single step (informal, Claude, R12, 2026-12-13).** The
single-step no-go also holds when P has repeated roots. Write
P(K) = c·∏ (K − θ_i)^(e_i) with distinct θ_i, F_i = K − θ_i, and
P(K) = c·M·f∘σ identically. Distinct F_i still differ by nonzero
constants, so all variables of M divide a single factor, say F_1. Write
F_1 = M_1·g_1, where M_1 is a monomial and no variable divides g_1. Then
M | M_1^(e_1), and

    f∘σ = c'·(F_1^(e_1)/M)·∏_(i≥2) F_i^(e_i).

The product has degree (d − e_1)·n while f∘σ has degree n, so d − e_1 ≤ 1.
* **One other simple factor (d = e_1 + 1).** Then F_1^(e_1)/M is constant,
  so F_1 = const·M_1 and K = θ_1 + const·M_1.
* **A pure power (P = c(K − θ)^e).** With A = r + m·θ we get
  A + m·μ·M_1·(g_1∘σ) = λ·(M_1^e/M)·g_1^e. If M_1^e/M is nonconstant, the
  right side has no constant term, so A = 0. Then g_1² divides g_1∘σ up
  to a monomial, which forces g_1 to be constant. If M = M_1^e, then
  λ·g_1^e − A = m·μ·M_1·(g_1∘σ). Its factors λ^(1/e)·g_1 − ζ^i·A^(1/e)
  differ by constants, so M_1 divides one of them. Comparing degrees
  gives e·deg g_1 = deg M_1 + deg g_1 ≤ 2·deg g_1. Hence e ≤ 2, and for
  e = 2 the cofactor is constant: g_1 = (α + h·M_1)/√λ.

In every case K, and hence the state f, is a polynomial in the single
monomial M_1. With one prime that monomial is p raised to one linear
form in the exponents, so again there is one counter. This removes
"repeated roots" from the escapes for single-step transitions.

For multi-step transitions the degree can drop at a repeated-root step,
so the monotonicity argument above does not extend. That case stays open.

Computational check: `scripts/polymaps_slow.py` scans 512 maps
T(2k) = k, T(2k+1) = a₂k² + a₁k + a₀ for starts below 1500 that neither
cycle nor exceed 10¹⁵⁰ within 6000 steps. Only four maps have such
orbits, each a single one-parameter family with odd parts 2^j + 1,
2^j − 1 or 2^j + 3. No two-parameter family appears.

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

### Linear expanding factors h(x) = (x+c)/2

Here S = {y : y + c = 2^e} is infinite. The first time a chain hits S,
it comes from a d ∉ S with g(d) = d·oddPart(d+c) ∈ S. With d + c = 2^v·u
(v ≥ 1, u odd ≥ 3) this is equivalent to

    (2d + c)² + c(2^(v+2) − c) = 2^(E+v+2).

The trivial solution u = 1 (d ∈ S) always exists, so by Bugeaud–Shorey
(at most one solution of x² + D = 2^n for odd D ∉ {7, 23, 2^k − 1}) a
non-trivial preimage needs D_v = c(2^(v+2) − c) exceptional or negative.
For fixed c, only finitely many v qualify, and they are computable. The
start must divide such a preimage, so **every map (x+c)/2 has a finite,
effectively computable exceptional set F_c with basin
{x : oddPart(x) ∈ S ∪ F_c}** (informal; the negative-D cases need
x² − D' = 2^n, which is effective by Baker-type bounds and has at most
4 solutions by Beukers 1980, cited secondhand). Exhaustive search over
odd d < 4·10⁶ (computational) gives the one-step preimages:

| c | 1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| preimages | 5 | none | 1 | 87 | 11 | 3 | none | none |

Their origins: c = 1 and c = 7 come from D = 7 (11² + 7 = 2^7 and
181² + 7 = 2^15); c = 5 from D = 15; c = 9 from D = 63 (31² + 63 = 2^10);
c = 11 from the negative case D = −33 (17² − 33 = 2^8). Checked in Lean:
`tri_classification` (c = 1), `lin3_classification` (c = 3, basin exactly
S), `lin5_classification` (c = 5, S ∪ {1}), via the generic step
`lin_generic` (non-exceptional positive D forces u = 1), and
`lin7_classification` (c = 7, under
`RamanujanNagell`, `BugeaudShorey` and the uniqueness statement
`BugeaudShoreyUnique`, numerically confirmed for odd D < 20000). For
c = 7 the orbit of x is bounded iff oddPart(x) + 7 is a power of 2 or
oddPart(x) = 87, since 87 + 7 = 2·47 and 87·47 + 7 = 2^12.

**Uniform form (Lean, `lin_uniform`).** For every odd c ≥ 3, under
`BugeaudShoreyUnique`, the procedure `decidePre (hlin c) M` decides
eventual periodicity as soon as the preimage equations at the finitely
many special w have their solutions d bounded by M. The special w are
those where D_w is nonpositive or exceptional, and `special_bound` shows
2^(w+3) ≤ c² + 23 for them: an exceptional D_w + 1 = 2^k with 2^(w+3)
small forces 2^(w+3) | c² − 1. `decidePre_correct` is the general chain
criterion behind it: only the one-step preimages of S need a bound, not
S itself (which is infinite here). For each fixed w the equation
x² ± |D_w| = 2^n has finitely many solutions, so such an M exists for
every c. Its value needs one solved equation per special w.

### A quadratic single-root factor h(y) = ((y+1)/2)² (R16)

T x = x(x+1)²/4 on odd x. A one-step preimage d = 2^W·v − 1 of
S = {y + 1 = 2^j} needs 2^W·v³ − v² + 1 = 2^n (`sq_pre`). Then 2^W
divides v² − 1 and (v² − 1)/2^W = v³ − 2^m is odd. So W = v₂(v² − 1), and
the condition is a single-variable one: **v³ − oddPart(v² − 1) is a power
of two**. Such a v puts a cube within v² of a power of two. Odd v < 10⁹
give only seven such near misses: v = 13, 51, 813, 3251, 330281,
1321123, 169103741. None is a solution
(`scripts/polymaps_square.py`). Under the named statement `SquarePre`
(no solution), `sq_classification`: the orbit of x is eventually periodic
iff oddPart(x) + 1 is a power of two. Status of `SquarePre`: for each
fixed W the cubic 2^W·v³ − v² + 1 takes power-of-two values only finitely
often (S-unit values of a polynomial with distinct roots; effective by
Baker-type bounds). Finiteness uniform in W, and the absence of any
solution, are open here (computational evidence only). Heuristically the
near misses number about log N and the extra divisibility makes a
solution very unlikely.

### All exponents h(y) = ((y+1)/2)^n, and a reduction to Wieferich primes

**Lean (`pow_classification`).** For every n ≥ 1 the same analysis
gives T x = x·((x+1)/2)^n. A preimage d = 2^W·v − 1 needs
2^W·v^(n+1) + 1 = v^n + 2^N (`pow_pre`). Under `PowPre n` (no such
solution), the orbit of x is eventually periodic iff oddPart(x) + 1 is a
power of two. `PowPre 2` is `SquarePre` (`powPre_two`). `PowPre 1` is
false (`not_powPre_one`): v = 3 gives the exceptional preimage 5 of the
triangular map.

**Computational.** For each m only v = ⌈2^(m/(n+1))⌉ can satisfy
0 < v^(n+1) − 2^m < v^n, so scanning m covers all v up to a power of
two (`scripts/polymaps_powers.py`). With m < 40000 there is no solution
for 2 ≤ n ≤ 10. That covers v < 2^13333 for n = 2 (previously v < 10⁹)
and v < 2^3636 for n = 10.

**Wieferich reduction (new as far as we found; Claude, 2026-12-13).
Optional Mathlib, `optional/sieve/Sieve/PowerChains.lean`:
`wieferich_of_sol`.** For n ≥ 2, every solution has a prime factor p | v
with p² | 2^(p−1) − 1 (checked; standard axioms). `powPre_of_wieferich`
restates this as a reduction of `PowPre n`. `n_one_needed` shows the bound
n ≥ 2 is necessary. The exclusion of the known Wieferich primes below is
informal plus a script check (`scripts/polymaps_wieferich.py`). Let n ≥ 2 and suppose (W, v, N) is a solution. The
equation says 2^N − 1 = v^n·d with d = 2^W·v − 1, and d is prime to v.
So for every prime p | v with e = v_p(v), v_p(2^N − 1) = n·e exactly.
Let o_p be the order of 2 mod p, so o_p | N, and let
w_p = v_p(2^(o_p) − 1) ≥ 1. Lifting the exponent (p odd) gives
v_p(2^N − 1) = w_p + v_p(N), hence **v_p(N) = n·e − w_p**. Size gives
2^N < 2^W·v^(n+1) ≤ v^(2n+1), because 2^W divides v^n − 1. So
**N < (2n+1)·log₂ v**.

* Non-Wieferich primes (w_p = 1) satisfy v_p(N) ≥ (n−1)·e. So if b is
  the part of v made of such primes, b^(n−1) divides N.
* If v has no Wieferich factor, then v^(n−1) ≤ N < (2n+1)·log₂ v.
  This leaves only n = 2 with v ≤ 21 and n = 3 with v = 3, and direct
  computation excludes all of them.
* If the only Wieferich factors are the known ones, 1093 (order 364,
  w = 2) and 3511 (order 1755, w = 2), then N is a multiple of 364 or
  1755, times 1093^(n·e₁−2)·3511^(n·e₂−2). This exceeds
  (2n+1)(e₁·log₂1093 + e₂·log₂3511 + log₂N/(n−1)) for every n ≥ 2 and
  every e₁, e₂. A script check covers n < 60 and e₁, e₂ < 8; larger
  values only make the left side grow faster than the right.

**Consequence.** For every n ≥ 2, a counterexample to `PowPre n` (so in
particular to `SquarePre`) has a prime factor p that is a Wieferich
prime other than 1093 and 3511, so p > 6.7·10^15 (Dorais–Klyve 2011
search; PrimeGrid reports a later search to about 2^64, not checked
here). Moreover o_p ≤ N < (2n+1)·log₂ v, and 2^(o_p) > p², since p²
divides 2^(o_p) − 1. So p must be a square factor of a Mersenne number
2^o − 1 with o < (2n+1)·log₂ v. Square factors of 2^o − 1 come only from
Wieferich primes. The remaining open input is therefore a statement about
Wieferich primes, not a uniform-in-W Diophantine finiteness. The Lean
proof avoids multiplicative orders: it applies lifting the exponent
(`Nat.emultiplicity_pow_sub_pow`) to x = 2^(p−1), using Fermat for p | x − 1.

[Exact register runs](EXACT_BUDGET.md) gives the checked binary divisibility and counting lemmas.

For the single odd affine rule and the cost of a direct odd-prime decrement see [dyadic affine updates](DYADIC_COST.md).

For translated prime codes see [rational cycles and visit densities](PERIODIC_TAGS.md).

### One odd letter (folklore)

For any polynomial odd branch F with N·F ∈ ℤ[x], a cycle with one odd
element y satisfies y ∣ N·F(0). Such cycles are therefore finite in
number and computable when F(0) ≠ 0. For 3x+1 this gives y ∣ 1.

See [finite-rank registers with additive tags](TRANSLATED_VISITS.md) for a bounded-gap obstruction on escape and a sharp logarithmic bound for distinct samples.

## Proposed bounded investigations

1. **Q1′, one denominator prime.** Can a map with T(pk) = k and
   expanding polynomials in x with coefficients in Z[1/p] be universal?
   See the [distinction and simulation cost](ONE_PRIME_INCREMENTS.md).
   The cofactor trick with one prime simulates one counter. Two counters would
   need, e.g., a = 2^u 3^v in k = p^a, and decrementing u would need a
   square root. Either find another encoding or an invariant that forces
   decidability. Test cases: the 2^j+1 family and the sweep's slowest
   orbits.
2. **Single-root chain maps.** Linear h = (x+c)/2 is done above (finite
   exceptional sets, Lean for c = 1, 3, 5, 7, and uniformly for odd c ≥ 3
   modulo finitely many equations per c, `lin_uniform`). First n = 2 case
   ((y+1)/2)² done under `SquarePre` (R16), and ((y+1)/2)^n for all n under
   `PowPre n`, which reduces to Wieferich primes above 6.7·10^15. Remaining:
   h = c(y−a)^n/N with n ≥ 2 in general. State
   the preimage equations and decide which instances follow from
   Bugeaud–Shorey or Ljunggren–Nagell type theorems. Each solved family is
   a Lean instance of `decide_correct` or of `tri_classification`.
3. **Prime modulus p** (POLYMAPS item 2): T(pk) = k, T(x) = x·h_r(x).
   The same chain on p-free parts, and Decide.lean generalizes. Locate
   where Conway's undecidability enters, namely contractions by primes
   other than the modulus.
4. **Fixed-map hardness in Lean.** Done for REACH by `halts_iff_fixed`
   and for PER by `per_iff` (R17; no third prime needed), with quadratic
   expansions. Open in Lean: a formal residue-class presentation of T
   (now the definition plus `k_affine`, `class_data`) and the machine-level
   undecidability itself.

## Residue graphs and rank certificates

R20 (Astra). [Rank.lean](Rank.lean) is checked with Std. The general
graph argument below is informal. No undecidability claim follows from
failure of a certificate.

### A finite test for eventual growth or descent

For unbounded positive-leading branches, put an edge r→s whenever a
number in class r can have its image in class s. Use a refinement M
of the dispatch modulus. For rational polynomial branches clear a
common denominator D and enumerate input residues modulo MD. On each
edge use the branch as a rational polynomial in the original input.
Paths may be spurious. The following sufficient test allows this.

* Mark a forward-closed set of growing vertices. At every rotation of
  every simple directed cycle within the set, require the composite
  F(X) to satisfy F(X)>X for all sufficiently large real X.
* Require F(X)<X for every simple cycle in the complement, again at
  every rotation. Acyclic vertices need no test.

Choose L above the target for REACH, large enough for these comparisons
and for strict monotonicity of every edge function on [L,∞). These
are finite polynomial tests. For example, each required positive
polynomial with leading coefficient a>0 is positive for X greater than
1 plus the sum of absolute lower coefficients divided by a. Apply the
same test to derivatives. Choose H≥L making every simple path image,
including the empty path, exceed L above H.

A growing start above H stays above L. To see this, induct on path
length and erase a simple cycle if a vertex repeats. All prefixes of
the shorter path stay above L by induction. Reinserting the cycle raises
the value at the repeated vertex, and strict monotonicity propagates
the gain through the suffix. This compares polynomial evaluations,
without asserting the shortened path is executable. In particular any
nonempty closed walk on the resulting orbit strictly raises the value
(erase down to the empty walk). Thus no integer repeats and the orbit
tends to infinity. In the complement a path staying above H cannot
continue forever. Between repeated visits to a vertex, erasing a simple
cycle increases the endpoint, and the shortened path still stays above
H since its suffix only increases. Erasing to the empty walk proves
strict descent between consecutive visits. Some vertex would have to
descend infinitely often. Consequently simulation stops at a repeat
or a growing vertex above H. For reachability test the target along
the simulation. A repeated integer closes the orbit and a growing exit
keeps it strictly above the target.

### A checked implementation for bounded runs of halvings

`Rank.Certificate T r K` asks for r(x)≥x and persistence of every
strict rank increase ending above K. Set M≥max(K,r(x),r(y)), omitting
y for PER. Inspect at most M+2 points. If a rank first exceeds M it
must strictly increase forever. Otherwise two values in [0,M] coincide.
`periodic_correct` and `reach_correct` prove correctness of the two Bool
tests. The latter stops before evaluating an unbounded tail. The bound
counts points, not bit operations.

Suppose even x maps to x/2. For odd x assume

    2^(d+1) ∤ T(x)     and     x>H ⇒ T(x)>3^d x.

Then `of_no_root` gives a certificate with K=3^d H. Give x weight
3^(d−v₂(x)) if v₂(x)≤d and weight 1 otherwise, including x=0.
Use weight times x as rank. An increase can only end in the nonzero
residues modulo 2^(d+1). There an even step triples the weight while
halving x, and above the threshold an odd step increases rank by the
growth assumption. This proof works for arbitrary odd updates. The
example `square_cert` uses T(x)=x²+1 on odds, d=1 and H=3.

### Where the graph test stops

For an odd update P(k) at x=2k+1 with integer coefficients and degree
at least two, a root modulo 2^h gives an odd edge to residue 0. From
0 every residue is graph-reachable by h halvings (start at 2^h times
the desired representative). Thus 0 lies on both a contracting self-loop
and a nonlinear simple cycle. It cannot be placed on either side of
the test. Without a root, nonzero residues are closed, and every cycle
there uses a nonlinear edge since repeated halvings of nonzero residues
strictly decrease the valuation. This proves the equivalence of the
graph test with absence of roots at that depth for this class.

[Finite enumeration](../../scripts/polymaps_rank.py) through h=8:
all 119 nonnegative maps of the original quadratic sweep fail. For
P(k)=ak²+bk+c with a even and b odd, the difference P(u)−P(v)
is (u−v) times an odd number. Hence every binary modulus gives a
permutation and a root. The extended sweep 1≤a≤6, −3≤b≤5, 0≤c≤7
contains 428 nonnegative maps (the minimum lies before k=50).
Of these 107, 60, 21, 16, 2 and 1 first pass at depths 1 through 6,
respectively. The remaining 221 are uncertified through depth 8.

For the ordinary, mirror and +5 affine updates, the odd shortcut is
3k+(3+b)/2 with b=1,−1,5. It is also a permutation. More directly,
residues 0 and −b give contracting even and expanding odd self-loops.
The expanding vertex reaches 0 by h odd steps in the graph modulo
2^h. Indeed start at −b+2^h t, whose h-th iterate is −b+3^h t,
and choose t large with 3^h t ≡ b modulo 2^h. Thus the expanding
vertex cannot be assigned to a closed growing set. Neither kind of loop
distinguishes a genuine integer cycle from a spurious path. An escape
proof would need to control which long paths lift from one fixed start.

## Unbounded stripping with a surviving odd factor

R22 (Astra). [OddFactor.lean](OddFactor.lean) (Std) handles a class
missed by the residue graph. Let F halve even inputs. Suppose that
for every odd x>H, oddPart(F(x))>x. There is no upper bound required
on the number of intervening halvings. Define

    B(0)=0,   B(n+1)=B(n)+2F(n)+2,
    r(x)=max(x, B(oddPart(x))−x).

Then r dominates x. Once r increases to a value above B(H+1), the
new state y satisfies 2y≤B(oddPart(y)). Indeed a halving cannot raise
the first term of the maximum. A step from an odd x≤H has F(x) below
the threshold, and an odd x>H moves to a level whose budget includes
2F(x). Thus oddPart(y)>H, a halving from y strictly increases rank,
and an odd step from y does too by the gap between successive budgets.
`certificate` formalizes this argument. `decide_correct` proves that
`decideBoth` decides PER and REACH for all initial states and targets
including zero. It scans original steps, so an even target between
two odd visits remains visible. The budgets can be very expensive.

`by_factor` suffices when F(x) has an odd factor exceeding x and a
positive cofactor. For example, P(k)=(4k+1)k on input x=2k+1 works
for H=1 (`example_cert`), even for k=2^j. For ordinary, mirror and +5
the odd update 3k+(3+b)/2 attains a multiple of 4 for arbitrarily
large k. The odd part there is at most (3k+(3+b)/2)/4 < 2k+1,
so this growth test fails for all three.

[Exact enumeration](../../scripts/polymaps_factor.py) over the 119
quadratics finds 14 with an odd affine factor exceeding 2k+1 for
k≥3, four with maximal such factor equal to 2k+1, two with factor
2k−1 and 99 irreducible over the rationals. This is a script result.
The four equality cases have a divisor chain above the low region,
but a power-of-two cofactor can return to the same odd input. In the
last two reducible cases, P(k)=(2k−1)(k−a) with a=0 or 1. Whenever
k−a is a large power of two, the next odd input is smaller by two.

### Allowing occasional decreases

Std, R22. `by_level` replaces growth of the odd input itself by growth
of any computable level L(x)≥x on sufficiently high odd returns. Apply
the budget construction to the running maximum of F and index it by L.
Then increasing from L(x) to any larger level supplies room for 2F(x)
because the running maximum at L(x) includes F(x). `lift_certificate`
isolates this argument from the particular budget.

Both remaining decreasing-factor quadratics have certificates
(`drop_cert`). Set L(x)=x when oddPart(k−a)=1, and L(x)=x+3 otherwise,
where k=floor(x/2). At odd x>11, a drop leads to y=x−2. The current
cofactor k−a is then even and greater than two. The next cofactor is
one less, odd and greater than one. Thus L(y)=x+1. Without a drop the
new odd input is at least 2(x−2)>x+3. This brings coverage to 16 of
the 20 reducible examples in the permutation sweep. The count combines
the exact script for 14 with the checked two-case family.

This kind of level cannot prove ordinary convergence. A start above
every level in the exceptional finite set can never return there if
the level keeps increasing. For ordinary, mirror and +5 there are
arbitrarily large odd inputs whose next odd value is fixed. Indeed
take x=(2^(j+1)−b)/3, choosing the parity of j so 2^(j+1) ≡ b
modulo 3 (b=1,−1,5). The next odd return is 1.

## The four equality cases

R24 (Astra), [ThreeBits.lean](ThreeBits.lean), Std. These are the
remaining reducible cases in the permutation sweep. For odd x=2k+1
the odd update is x times one of k, k+1, k+2, 3k+1. The middle two
periodicity tests are already covered by `tri_classification`
(RamanujanNagell and BugeaudShorey) and `lin3_classification`
(BugeaudShorey and BugeaudShoreyUnique). See the named inputs above.

For k and 3k+1 set h(x)=(ax−1)/2 with a=1 or 3. Let d=oddPart(x).
Under the explicit input `Szalay`, `ThreeBits.classification` gives
eventual periodicity exactly when x=0, d=1 or oddPart(h(d))=1.
This includes the transition 1→0 when a=1. The proof uses a positive
replacement for h at 1. Divisibility ensures that an orbit starting
with d>1 never encounters the changed branch.

For d>1 odd, write h(d)=2^w v with v odd. If the next odd state dv
has h(dv)=2^n, then

    (4h(d)+1)² = 2^(w+3+n+1) + 2^(w+3) + 1.

[László Szalay, 2002, Theorem 1](https://doi.org/10.1016/S0019-3577(02)90011-X)
classifies these squares. Neither exceptional root 7 or 23 is 1
modulo 4. In the infinite family the root is 2^(w+2)+1, giving v=1.
Thus there is no nontrivial preimage of a periodic odd state.
Lean checks the reduction and uses the published classification as
a named hypothesis. It does not formalize the paper.

The 14 large-factor and two decreasing-factor counts use the exact
factor script together with R22. Taken with the four cases here
they give periodicity tests for all 20 reducible examples under the
listed inputs. This is a synthesis, not a Lean theorem enumerating
the sweep. The 99 irreducible examples remain outside this argument.
The odd shortcut for translation b=1,−1,5 cannot have x as a factor
at every odd x since it would require x to divide b.

### Point reachability needs no Diophantine input

For all four equality cases, [ChainReach.lean](ChainReach.lean)
decides REACH unconditionally. More generally, suppose that an odd
input z goes to z·h(z), and h(z)>0 whenever z is odd and z>H. For
target y put L=max(H,y). Once the odd part exceeds L it cannot drop
back. Thus every prefix reaching y stays below or equal to

    M = max(x, max { T(z) : z≤L }).

An even step decreases or fixes the value, and every preceding odd
input is at most L. A scan of M+2 points suffices by pigeonhole.
`Rank.reach_of_prefix` makes this a reusable stopping criterion.
`ChainReach.correct` includes target zero and all intervening even
targets. Positivity beyond H is essential to this proof.

`ChainReach.separation` applies this test to the exact map of
`halting_reduction`. For a computable Boolean predicate the point
reachability test terminates, yet PER represents existential search
for a witness to that predicate. Taking bounded halting tests gives
the usual computability separation informally. The Lean statement
pairs the search algorithm with the reduction, without a machine
formalization. The coding map uses a general computable factor h,
so it does not establish a separation for polynomial branches.

## Expanding transfers

[Partial rational-base survival](RationalSurvival.md) characterizes
two-phase escape at each expanding nonintegral crossing ratio by
oracle reductions. It separates the uniform construction from the
finite advice used to compile a fixed table to one query.

## Counting rational survival paths

[Residue paths](SurvivalPaths.md) count each finite itinerary by
one congruence class, compute the survivor density with a power
saving and give logarithmic decision time in recurrence steps
when the unresolved components have only simple cycles.

## Stopping-time statistics

[Single-cycle transfers](TransferTail.md) have a stepwise power
tail for the limiting normalized time to the first fixed point.
All encoded inputs converge, even when the empirical mean diverges.

## Local restrictions on multiplicative encodings

[Signed Sidon windows](SignedSidon.md) exclude repeated products,
including three distinct terms of a geometric progression, above
an explicit height depending on the odd jump count and table.
The estimate allows signed translations and varying odd slopes.

## Odd-step ratios and fixed registers

[Ratio dissociation](RatioProducts.md) forces exponentially many
distinct subset products in high windows, including products of
disjoint block ratios. The obstruction applies to bounded changes
of a fixed list of multiplicative registers.

## Variable odd-jump cost

[Tagged register time](RegisterTime.md) bounds cumulative payload
bit lengths by the total number of odd jumps and an initial
valuation term for a fixed finite set of payload ratios. The
initial term cancels on a closed tagged lap.

## Common prime support without a finite alphabet

[Support costs](SupportCost.md) bound cumulative payload bit length
for one representative of each exact class. A closed path shows
why repeated exact visits require a separate hypothesis.

## Tagged returns with deterministic residue choices

[Guarded returns](GuardedReturns.md) characterize failure of a
uniform cumulative bit-length bound by periodicity of a rational
tag paired with an odd-modulus residue. With binary guards alone
and a positive odd integer tag, the full-support test reduces
to pure periodicity of the tag itself.
