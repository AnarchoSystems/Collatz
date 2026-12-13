# Residue-polynomial maps: assessment and a first classified class

Response to prompt `2026-12-13-classify-residue-polynomial-maps` (R10,
Claude Opus, 2026-12-13). Lean: [Polymaps.lean](Polymaps.lean) (namespace `Collatz.Polymaps`).

Setting: fix m ≥ 2, write x = mk + r, and set T(x) = P_r(k) with P_r an
integer-valued polynomial, nonnegative on ℕ. Affine P_r gives exactly the
generalized Collatz functions of Conway and Matthews–Watts.

## Literature and what transfers (labels as in LITERATURE.md)

* **Known, affine branches.** Conway (1972): for *multiplicative*
  generalized Collatz maps g(x) = q_r x (q_r rational), "does some
  iterate reach a power of 2" is undecidable (FRACTRAN). Kurtz–Simon
  (2007): "every orbit reaches 1" is Π⁰₂-complete for affine branches.
  So the uniform question over a whole map is not decidable in general;
  decidability can only be sought in explicit subclasses.
* **Known, heuristics.** Matthews–Watts / Matthews (Ultimate Challenge,
  2010): with gcd(a_r, m) = 1 the residues are equidistributed and
  ∏ a_r versus m^m predicts eventual periodicity or divergence of almost
  all orbits; otherwise a Markov chain on residues.
* **Known, arithmetic.** For prime m = p and integer coefficients, the
  "Terras property" (x mod p^n ↔ first n residues, a bijection) holds iff
  every branch P_r permutes ℤ_p (Hensel; for p = 2, Rivest's criterion:
  a₁ odd, a₂+a₄+… and a₃+a₅+… even). Then each periodic word still has
  exactly one p-adic periodic point (the inverse branch is a contraction),
  as in Böhm–Sontacchi, but for degree ≥ 2 that point is generically an
  **irrational algebraic p-adic number**, not a rational: the "rational
  cycles for every word" picture of 3x+b breaks. Not yet written up in
  Lean (informal deduction).
* **Folklore.** If every branch has degree ≥ 2, then T(x) > x above an
  explicit N, so all cycles lie in [0, N] and every orbit either enters
  a cycle below N or increases monotonically: everything is decidable
  by a finite computation. Degree-0 branches are resets; the interesting
  mixtures are degree 1 contraction with degree ≥ 2 expansion.
* **New here (as far as we found):** the divisor-chain class below, and
  its reduction of cycle classification to S-unit/Ramanujan–Nagell type
  equations. No source on polynomial-branch Collatz maps was found in a
  first search; this needs a deeper literature check.

What transfers from the factory: the composed return equation for a
fixed word (for degree ≥ 2 it becomes a polynomial equation Q_w(x) = x of
degree ∏ deg P, with finitely many roots), and the residue/word
bookkeeping. What does not: the affine identity D·x = b·C and everything
built on it (capacity, sieve counts) is specific to degree 1.

## The divisor-chain class (checked in Lean, Std only)

m = 2, T(2k) = k, and T(x) = x·h(x) for odd x with h(x) ≥ 1 an integer.
(Example branches: P_1(k) = (2k+1)(k+1) for h = (x+1)/2;
P_1(k) = (2k+1)(k²+k+2)/2 for h = (x²+7)/8, integer valued with rational
coefficients.)

**Invariant.** oddPart(x) divides oddPart(T x) (`chain`). Contraction only
removes the modulus prime; expansion multiplies by the state itself.

* `periodic_iff`: an odd y is periodic iff h(y) is a power of 2.
* `dichotomy`: every orbit from x > 0 reaches such a y (then it is
  eventually periodic, `eventually_periodic`) or **tends to infinity**.
  Both cycles and escape are fully explained; there is no third behaviour.
* `tri_periodic`: for T(x) = x(x+1)/2 on odd x the cycles are exactly the
  Mersenne numbers 2^e − 1: infinitely many cycles, all "trivial" in the
  sense of one odd element each. In this class *every* cycle has one odd
  element (odd parts along a cycle are all equal), so "distinguished"
  cycles are classified by the Diophantine equation h(y) = 2^e.
* `rn_periodic`, `rn_classification` (hypothesis `RamanujanNagell`,
  Nagell 1948): for T(x) = x(x²+7)/8 on odd x there are exactly five
  cycles (1, 3, 5, 11, 181), and the orbit of x is eventually periodic iff
  oddPart(x) ∈ {1, 3, 5, 11, 181}; every other orbit tends to infinity.
  Basins are finite in odd part because a start must divide its cycle.
  Numerical check (x < 3000): 47 bounded orbits, matching the theorem.

**Triangular basin (checked in Lean under two named inputs).**
`tri_classification` (hypotheses `RamanujanNagell`, `BugeaudShorey`): For T(x) = x(x+1)/2 the
orbit of x is eventually periodic iff oddPart(x) is a Mersenne number or
5. Proof: if a non-Mersenne odd d has g(d) = d·oddPart(d+1) = 2^e − 1,
write d+1 = 2^v u, u = 1 + 2^v t (t ≥ 1). Then
X = 2^(2v+1) t + 2^(v+1) − 1 satisfies X² + (2^(v+2) − 1) = 2^(e+v+2).
By Bugeaud–Shorey 2001 (Le–Soydan survey, arXiv 2001.09617, Thm 2.1(iv))
for v ≥ 2 the only solutions are X = 1 and X = 2^(v+1) − 1, both with
t ≤ 0; for v = 1 (D = 7) Nagell leaves X = 11, i.e. d = 5. A predecessor
of 5 divides 5, so the chain stops. Search to 2·10⁶ agrees (only 5).
Lean: `tri_identity` is the identity, with X = 2d+1 and P = 2^v;
`tri_preimage` is the key step (d = 5); `tri_backward` walks the odd-part
chain back to the start. `BugeaudShorey` is stated as
x² + 2^(k+4) = 2^n + 1 → x = 1 ∨ x + 1 = 2^(k+3), the case r ≥ 2 of
Le–Soydan Thm 2.1(iv) (wording rechecked 2026-12-13);
`bugeaudShorey_solutions` checks that both listed solutions occur, and a
search over k < 40, n < 400 found no other solution.

## Mirror and ordinary Collatz

Mirror x(x−1)/2: same invariant, cycles at y = 2^e + 1 and the absorbing
0 (h(1) = 0 violates `Pos`; the domain must exclude it). Numerically
(x < 3000) only orbits with odd part 2^e + 1 are bounded.

Distinguishing step: for 3x+1, the mirror 3x−1 and the +5 factory map the
odd branch is not a multiple of the state, so oddPart(x) ∤ oddPart(T x)
and no divisibility order is preserved. Conway's undecidable multiplicative
maps fail it the other way: their contractions divide by primes other than
the modulus. The chain therefore needs both conditions; it says nothing
about 3x+1 and is not a reduction of it.

## Quadratic branches with the Terras property (item 4, numerical)

Sweep [`scripts/polymaps_quadratic.py`](../../scripts/polymaps_quadratic.py): T(2k) = k, T(2k+1) = a₂k² + a₁k + a₀
with a₂ ∈ {2,4,6}, a₁ ∈ {−3,…,5} odd, 0 ≤ a₀ ≤ 7 (all 2-adic permutations
by Rivest's criterion), starts 1 ≤ x < 3000, "escape" = exceeding 10⁸⁰
within 4000 steps. Computational evidence only.

* 119 maps (one with a negative value is skipped). In every map at least
  97% of starts escape (minimum 2922 of 2999).
* **Cycles with two or more odd letters do occur**, always with small
  elements, e.g. a = (4,−1,5): 5 → 19 → 320 → … → 5 (F(19) = 2⁶·5), and
  a = (6,3,7): 7 → 70 → 35 → 1792 = 2⁸·7. So the generic irrationality of
  the 2-adic periodic point does not exclude integer cycles; they arise
  where a small value happens to land on a 2-power multiple of an earlier
  state. 15 of the 119 maps have one (starts < 3000).
* Exactly four maps have more than two cycles, and all four are chain
  maps, i.e. 2k+1 divides P(k): (2,1,0), (2,3,1), (2,5,2), (6,5,1), i.e.
  x(x−1)/2, x(x+1)/2, x(x+3)/2, x(3x−1)/2. The last has the infinite
  family y = (2^(2j+1)+1)/3 (8 cycles below 2·10⁴).

**One-odd-letter cycles (folklore, informal deduction).** If the odd
branch is a polynomial F with N·F ∈ ℤ[x], a cycle whose only odd element
is y satisfies F(y) = 2^e·y, hence y ∣ N·F(0). So for F(0) ≠ 0 there are
finitely many such cycles and they are found by a divisor check (3x+1:
y ∣ 1; 3x−1: y = 1; this covers item 3, T(x) = x·h(x) + c, with y ∣ N·c).
For F(0) = 0, F(x) = x·G(x), and one is in the chain class above whenever
G is integer valued on odd x. The open difficulty in
every class is the same as for 3x+1: cycles with several odd letters and
proving escape of a specific orbit, which the chain invariant settles only
when F(0) = 0.

## Computability classification

See [COMPUTABILITY.md](COMPUTABILITY.md) (R11): arithmetical complexity,
known undecidability, decidable subclasses, and the Lean contrast between
the chain dichotomy and decision procedures (`halting_reduction`,
`decide_correct`).

## Proposed next investigations (bounded)

1. Done: `tri_classification`.
2. Prime modulus p: T(pk) = k, T(x) = x·h_r(x) for p ∤ x. Same chain on
   p-free parts; cycles ↔ h_r(y) a power of p. Constant h_r gives a
   decidable sub-case of Conway's class; locate exactly where undecidability
   enters (contraction by non-modulus primes).
3. Break the chain minimally: T(x) = x·h(x) + c. For c ≠ 0 the chain
   fails; measure on examples how cycles reappear (this is where the
   3x+1 phenomena should start).
4. (Answered numerically above: yes, such cycles exist.) Quadratic branches with the Terras property (e.g. 2k² + 3k + 1 is a
   2-adic permutation, giving T(x) = x(x+1)/2 — the triangular map is in
   this class). Test whether integer cycles of words with ≥ 2 odd letters
   exist beyond the chain class, where the periodic point is algebraic.
