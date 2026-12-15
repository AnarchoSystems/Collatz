# First meetings before descent at a fixed clock

**Paper proof (PR #178), not independently checked.** No Lean. The
submission's small exact checks were not reproduced here.

## Statement

T halves even inputs and sends odd x to (3x+1)/2. D(x) is the first time
the orbit of x is below x. H(x) is the first time it hits the complete
orbit of some positive integer less than x. Time zero is allowed, and a
missing time is ∞. Put

    λ = log₂ 3,  α = 1/λ,  p = 1 − α,  h = H₂(α),
    ρ = 2^(h−1),  f(n) = (n+1)^(−3/2),  F(n) = ρ^n f(n).

Then for every sufficiently large integer t, using natural densities
(sample limit first) and absolute constants,

    dens{H = t < D} ≍ dens{H = t} ≍ F(t).                        (1)

The lower bound still holds when the smaller visitor is restricted to a
fixed number K of consecutive odd moves. The proof gives no leading
constant, no uniform finite-sample version, and no statement about any
individual orbit.

Context: rStation paper 178 (Weaver, §§2–3, manuscript) gives the tail
order and leaves the individual atom lower bound open. The argument
adapts the inverse-gain setup and squared crossing bound of that paper,
the bridge veto of rStation 176 §5.4, and the killed-walk method of
rStation 28. None of these were replayed here. New ingredients: control
of **sums** of inverse gains that is uniform under affine root changes,
tuning the exact length with shortest paths, and protecting the winner
against longer arrivals by counting integer offsets.

## 1. Inverse coding

Take a root y in Z₃. The letters are E(y) = 2y and O(y) = (2y−1)/3, where
O is legal only for y ≡ 2 mod 3. Let π be Haar measure. Take a word of
length n containing b letters O, and let g = 3^b/2^n be its gain. Its
endpoint is

    (y − C)/g,   C = (1/3) Σ g_i,                                 (2)

where g_i runs over the prefix gains just after each O. Legality fixes
one class mod 3^b, and on that class the endpoint is Haar uniform. At
positive integer roots, every legal inverse word is a genuine positive
path.

Target (N = t − 1): a set of roots of mass ≫ F(N) with
y ≡ −2 mod 3^K for a large fixed K, and with a unique gain-maximizing
inverse word. That word must have length N and gain B in a fixed
interval strictly inside (2, 2(3/2)^K).

## 2. Shortest paths and an exact extension

At a unit root let n_b be the shortest length stopping on O number b,
with n_0 = 0. Then

    1 ≤ n_(b+1) − n_b ≤ 4.                                        (3)

One or two steps reach the next O from a unit. If a shortest path ends
on a multiple of 3, inserting EE before its last O maps the endpoint u
to 4u+1. So n_b depends only on y mod 3^b.

**Extension lemma.** Suppose that on a class through depth b ≥ 1, all
legal paths with ≤ b odd letters have C ≤ D₀ and gain ≤ D₀, where D₀ ≥ 1.
Assume n = n_b < N, put m = N − n, and require
B = (3^b/2^n)(3/2)^m ≥ 100 D₀. Require the shortest-path endpoint to be
−1 mod 3^m and the new endpoint u to be ≡ 0 mod 3, which costs
3^(−m−1). Then on ≥ 3% of the remaining class the extended word is the
unique maximizer.

Proof: put y₀ = C₀ − g₀. It is dyadic with |y₀| ≤ D₀, and
y = y₀ + B(u+1). A rival stopped at depth b+m with length N+j ends at
2^j(u+1) − l, where l = (C − y₀)2^j/B is an **odd integer**. With
δ = D₀/B ≤ 0.01,

    −δ 2^j ≤ l ≤ (1 + 2δ) 2^j.                                    (5)

For j = 0 only l = 1 is possible, and forward determinism makes the
rival identical. For j = 1 again l = 1, so the endpoint is ≡ 1 mod 3.

The crossing bound used: at a Haar root, P(some gain > a) ≤ a^(−2). This
uses letter probabilities 3/4 for O and 1/4 for E, which give mass
3^(−b)g² per word. Conditioned on residue 2 the bound is (12/5)a^(−2), and
on residue 1 it is (3/5)a^(−2). For j ≥ 2 there are
≤ (1+3δ)2^(j−1) + 1 odd choices of l. So an improvement has probability
≤ 3/20 + (12/5)Σ_{j≥2}[(1+3δ)2^(j−1)+1]4^(−j) = 0.95 + 1.8δ ≤ 0.968,
with no independence among rivals needed.

## 3. Critical bridges and affine-uniform bounds

S_i is the centered walk: λ times the number of odds so far, minus i,
with odd probability α. **Bridge estimate:** for either sign, started at
x ≥ 0, P(stay ≥ 0 for n steps and end in [y, y+1]) is

    ≪ (1+x)(1+y) f(n).                                            (6)

The proof uses Stirling point masses, a survival bound O((1+x)/√n) from
the stopped mean with overshoot ≤ 1, and a split into thirds.

Retained bridges have length N, r = ceil(αN) odd letters, all S_i ≥ 0,
and L = (1/3)Σ 2^(−S_i) ≤ C₁ (sum over pre-odd times). They have
probability ≫ f(N), by rotation at a minimum, and E[L; event] = O(f(N))
by (6). Each terminal class mod 3^r carries ≤ floor(C₁) + 1 bridges.

**Uniform estimate (7).** Let w be any affine function of v with ternary
unit slope and integral constant, and let A ≥ 1. The probability of a
retained bridge for which some inverse path at w with ≤ r odd letters
has gain or C above C₂2^A is ≪ (1+A)^c p^A f(N). Bad paths are stopped
at the first crossing S > A, or at more than 2^(j/2) O-visits to a strip
A−j−1 < S ≤ A−j. Crossings cost O((1+A)f(b)) at depth b. Strip events
cost ≪ (1+A+j)^c 2^(−2j) f(b), by a fourth moment computed with (6) on
five pieces. The transfer to bridges compares the bridge suffix with the
chosen bad word at ratio ≤ p^(A−j−1+z−d) over O(2^z) suffixes. Summing
over m' and b gives O(f(N)), and the strip sum converges since 4p > 1.
Only the action of w modulo each 3^b is used.

## 4. Forcing a small visitor

On y ≡ −2 mod 3^K, every word stopped at odd depth K is legal at −2 and
ends at −s, with s a positive odd integer. In absolute value these words
reverse mirror segments, and those never repeat a state below their
fixed point 1. For a prefix with absolute endpoint a,

    g = (2/a) ∏(1 − 1/(3u))^(−1) ≤ 2(K+1)/a,

so every C through depth K is O((K+1)²), and Σ g^σ ≪_σ (K+1)^σ for each
σ > 1 (8). Fix a shortest path through depth K with endpoint v. Every
other stopped endpoint is an affine function of v as in (7). Apply (7)
with A = log₂(P/g), P = (K+1)^6, and 1 < σ < −log₂ p. The excluded mass
is o(f(N)) as K grows, uniformly in N. On the remaining classes every
path through K + r odd letters has gain and C ≤ D₀ = C₃(K+1)^6, by the
composition law C = C₁ + g₁C₂.

## 5. Selecting the exact length

Put e_b = n_b − b and B_b = 3^(N−e_b)/2^N. This sequence is
nonincreasing and drops by a factor ≤ 27 per step. Choose
W = (3/2)^(K/2) > 100 D₀ with 27W < 2(3/2)^K. At the first b with
B_b ≤ 27W we have W < B_b ≤ 27W and n_b < N. Discard bridges whose first
J bits contain fewer than pJ/2 even letters, at cost
O((J+1)e^(−c'J) f(N)). Then e_(b') ≤ 3K + N − r − pJ/2 at b' = K + r − J,
which forces b > b' and m = N − n_b = O_K(1). Retained bridges have
equal bit probability ≍ 2^(−hN), so the root mass is
≫ 3^(−K−r) 2^(hN) f(N) ≫_K F(N). Coarsening to classes mod 3^b at the cut
gives equal or disjoint classes, and §2 then costs a fixed factor.

## 6. Passage to integers

**Cutoff lemma.** Let u(q) be the least positive source reaching q. The
upper density of q ≤ Y whose first visit by u(q) takes more than J steps
tends to 0 as J → ∞. Proof sketch: T^M(q) < 2^(−0.1M)Y outside an
exponentially small fraction. Mark the last low state, so each mark
accounts for ≤ M+1 targets. Sources slower than J do not drop through
J steps, and these are rare by the binomial bound. Hence {H > i} is
periodic up to a vanishing density, and the densities in (1) exist.

Lower bound: take J ≥ N and impose even y, at cost 1/2 by CRT. For
large y the unique maximizer gives u(y) = x ≤ X with H(x) > N. Also
y/2 > x, while K odd inverses from y/2 give a source below
y/(2(3/2)^K) < x. Hence H(x) = N+1 < D(x), and y ↦ x is injective since
T^N x = y.

Upper bound: H > N forbids descent through N. Only words with every
nonempty prefix of positive displacement contribute. By (6) there are
O(2^(hN) f(N)) such words, each of density 2^(−N) by the parity–residue
bijection.

## Controls, scope and open obligations

* **Mirror and +5.** Use the normalized root y/b in Z₃ with b = −1 or 5.
  This change preserves measure, endpoints become (y − bC)/g with the
  same slopes, and the K-step visitor changes by a bounded term. So (1)
  holds for both controls, and nothing separates the ordinary map.
* **Cycles and escape.** A nontrivial cycle or escape with least member
  x > 1 gives H(x) = ∞. Density at fixed clocks cannot exclude a single
  such integer, so neither case is excluded.
* **Open.** Independent checking of (6), (7) and the transfer step in
  §3; a leading constant; a uniform finite-sample version; any
  statement for individual orbits.
* Reported checks (not reproduced): all increments in (3) occur for the
  1458 units mod 3^7 with b ≤ 7, and 300 offset cases satisfy (5) with
  l = 1 for j < 2.
* Related: [odd-climb-bypass](odd-climb-bypass.md) (predecessor
  densities) and the [ancestors row](../../obstructions/ancestors/).
