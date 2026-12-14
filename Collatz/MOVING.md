# Moving binary forms on a Collatz trajectory

Active lead from the [tensor investigation](../obstructions/tensors/README.md).
The source is [The abc conjecture, Theorem B](https://github.com/openai/math/blob/main/preprints/The-abc-conjecture-December-11-2026/paper.pdf),
family 383. Treat it as an external hypothesis. The following outline
is supplemented by a [checked conditional reduction](#lean-handoff).

For r≥2 positions i≤N with distinct cumulative odd counts, put
A_i=3^a_i, D_i=2^i, C_i=D_i x_i−A_i x. Select the squarefree form

    F(X,Y) = Y ∏ (A_i X + C_i Y).

A difference of odd counts forces a positive segment correction, so
C_i/A_i strictly increases between these cuts. All odd input positions
qualify. The extra Y contributes a mark at infinity at no finite cost.
The coefficients of each factor are bounded by 6^(N+1) by affine_error.
Theorem B over Q, degree r+1, η=1/2, gives for some fixed K_r

    x^(2r−3) ≤ (6^(N+1))^K_r · (2R)^2,

where every prime dividing any selected x_i divides R. Indeed the
coefficient height is bounded by the sum of log(A_i+C_i), and evaluating
at (x:1) gives ∏ 2^i x_i. Removing content can only reduce the prime
support. Only the distinct primes in the UNION count. The crucial
uniformity is that K_r is independent of the positions, x and the word.

For d≥2 set r=2d. If every selected state has rad(x_i)^d ≤ x_i^(d−1),
take R=∏rad(x_i) and use x_i≤2^N x. Raising the last display to d
leaves a factor x^d on the left. Thus log x ≤ O_d(N+1). For a small
enough constant c_d there are fewer than 2d such odd inputs in the
first c_d log x steps of a large start. Along an escape this implies
zero density among odd inputs, using arbitrarily long fixed windows
and t≤2a+O(1) from x_t≤2^(2a−t)x. For cycles take windows around
the whole lap with large minimum. This still permits states with
mostly fresh primes. It does not yet distinguish the mirror or +b,
where normalized corrections are strictly decreasing or increasing
under the same choice of cuts.

Second probe. Use z_i=2x_i+1 instead. Then 2z_{i+1}=3^p z_i+1
for parity p. All positions, even successive halvings, have distinct
normalized intercepts. The same argument applies to the union of
prime divisors of z_i at arbitrary positions. The mirror has z=2x−1
and correction −1. For fixed +b use z=2x+b. The open question is
whether a counterexample must force a radical loss at many positions.

## Lean handoff

[Moving.lean](Moving.lean) checks both routes in one proof.
`MovingBound r K` is the explicit integer hypothesis. For affine
factors with positive slopes and nonnegative intercepts bounded by
H≥2, strictly ordered roots up to sign, and values supported on R,
it asserts z^(2r−3) ≤ H^K R². Supported means dividing some power
of R. Existence of K for each fixed r≥2 follows on paper from the
manuscript statement above by absorbing constants and the coefficient
height into K. This existence has not been proved in the repository.

*Derivation checked against the manuscript (Claude, 2026-12-13).* The
paper (p. 2) states Theorem B as: for d ≥ 1, r' ≥ 3, η > 0, every number
field K of degree ≤ d, squarefree binary form F of degree r' and P off
its zeros, (r'−2−η)h(P) ≤ N_K(F,P) + C_{d,r',η}(1 + h(F) + δ_K), where
N_K counts each prime once at which the reductions of the primitive F
and P meet. Take K = Q (δ = 0), F = Y·∏(A_i X + B_i Y), r' = r+1,
η = 1/2 and P = (z:1). The roots −B_i/A_i are distinct by the strict
ordering and differ from ∞, so F is squarefree. h(P) = log z,
N ≤ log R because every counted prime divides some A_i z + B_i, and
h(F) ≤ r·log(2H). Doubling gives z^(2r−3) ≤ e^(2C)(2H)^(2Cr)R², which
is at most H^K R² for H ≥ 2 and K depending only on r. The manuscript
does not claim effective constants, and the release does not formalize
this theorem.

The observable is (c+1)x+c with c=0 or 1. Its one-step correction
is 1 on an odd input and c otherwise. The proof uses the sharper
bound B_i+2^i≤3^i for the accumulated correction B_i, and takes
H=3^(N+1). Every pair of selected positions has increasing normalized
intercepts if the earlier one has positive correction. Thus the
ordinary test uses odd inputs, the centered test allows all inputs.
`union_bound` counts the joint prime support, without charging
twice for common prime factors.

For d≥2 let K be the constant for r=2d and put L=2K+2+4(d−1).
The checked `log_window` says that whenever x>2^((N+1)L), at most
2d−1 eligible positions in 0 through N can have rad(z_i)^d ≤
z_i^(d−1). In Lean, `Cheap` uses an existential positive support R
with R^d≤z_i^(d−1), avoiding a factorization library. For example
with d=2 there cannot be four perfect squares among the eligible
observations. The checks for c=0 and c=1 are separate.
`escape` gives both conclusions for every sufficiently late start
of one escaping orbit for each fixed N. The additional density
argument and the extensions to other translations are on paper.

What is missing is a source of many highly repeated prime factors.
A large smooth number can be squarefree and need not be Cheap.
Likewise, a neutral average parity multiplier controls only the
prime 2 removed during the dynamics. It gives no direct loss in
the radical of the remaining odd state.

## Calibration: what classical abc alone gives

Paper remark (Claude, 2026-12-13). Classical abc is now derived from the
openai/math release (`Diophantine.ABC`, see HANDOFF). Theorem B is still
missing. This fixes how much `MovingBound` adds.

* **Pairs, uniformly.** For two eligible positions i<j put
  f_i = 2^i z_i = A_i x + C_i, as in the first section. Then
  A_j f_i − A_i f_j = Δ is a nonzero integer with |Δ| ≤ H² and
  H = 3^(N+1). Also f_i ≥ x and rad(f_i) ≤ 2 rad(z_i). Apply abc with
  exponent 1+1/q to this triple after removing the gcd, which divides Δ.
  This gives x ≤ H^c·rad(z_i z_j)^(1+1/q), with c and the constant independent of
  the positions, x and the word. Hence for any fixed θ < 1/2 and
  x > 2^(C(θ)·(N+1)), **at most one** eligible position among the first
  N+1 has rad(z_i) ≤ z_i^θ.
* **More factors do not help.** Multiplying the pair bounds over all
  pairs of r positions gives only rad(∏ z_i) ≥ x^(r/2 − ε)/H^c. Theorem B
  gives x^(r−1−ε), and `MovingBound` asks for x^(r−3/2). So
  `MovingBound r K` follows from abc for r = 2 only. In that case
  `Cheap 1` forces z = 1, so the case is useless. The threshold θ < 1/2
  above cannot be raised from abc alone with these linear forms.
* **Mirror.** The pair argument needs only Δ ≠ 0. It applies equally
  to the mirror and to fixed translations, so it separates nothing,
  just like `log_window`.

Thus the content of the Theorem B input is to raise the
powerfulness threshold from 1/2 to 1 − 1/d. Neither version supplies a
reason for a counterexample to have powerful states. Not formalized,
because the conclusion is strictly weaker than `log_window` and has no
consumer.

## Wave primes

[Verger-Gaugry, pp. 2–4 and 7](https://arxiv.org/pdf/2611.14569)
(preprint, Theorem 1.2 and Conjecture 3.2) considers maximal odd runs of
length k ≥ 2, called waves, from a local minimum μ through the first even
peak. The generated primes divide μ+1 or some Tʲ(μ) for 1 ≤ j ≤ k.
Theorem 1.2(iii) assumes uniformly bounded k on a divergent orbit.

[Waves.lean](Waves.lean) removes that restriction for this conclusion.

* `Waves.cofinal` finds arbitrarily late even–odd–odd triples on every
  injective orbit. An infinite odd tail would make its starting value
  plus one divisible by every power of two. From an even input x ≥ 8,
  either a wave starts next or we reach a smaller even input after
  halving or after halving and taking one odd step.
* `Waves.first_pair` takes any odd μ. Write y = T(μ). Then
  y+1 = 3((μ+1)/2). If μ+1 and y divide powers of R > 0, the product
  y(y+1) divides a power of 3R. Apply `Diophantine.ABC q B` to y and 1
  to obtain (y+1)^q ≤ B(3R)^(q+1).
* `Waves.escape` uses q = 1. For each fixed R, eventually **every**
  wave violates this joint support condition since y tends to infinity.
  Taking R to be the product of any finite prime set gives the
  infinite-union conclusion on paper. The Std theorem retains abc
  explicitly, with a separate [external derivation](../optional/oai-abc/Bridge.lean).

There is also a short paper proof using the classical S-unit theorem
([Evertse, 1984](https://pub.math.leidenuniv.nl/~evertsejh/publications.shtml), item 4, for
two-variable finiteness). Enlarge a putative finite set by 2
and 3. Then (y+1, −y) solves u+v=1 in its rational units, with distinct
y on escape. This argument only needs j=1. It avoids any need to include
μ itself at j=0 in the preprint's proof. No novelty claim.

**Comparison.** Moving.escape controls many individual small radicals in
a short window. It does not directly observe μ+1. Both tests penalize
limited support, and both permit mostly squarefree states with fresh
primes. Even infinitely many generated primes need not imply positive
density in the preprint's sense. No inference here forces the radical
loss needed for a contradiction.

**Controls (paper).** With signed translation b the identity is
y+b = 3(μ+b)/2. For a hypothetical escape, enlarge the finite prime
set by primes dividing 6b and use ((y+b)/b, −y/b) in the same equation
for all sufficiently large minima. This works for the mirror and +5.
For cycles, mirror 10 → 5 → 7 → 10 and +5 at 46 → 23 → 37 → 58 → 29 → 46
have height two and repeat their finite supports. The latter wave gives
28, 37, 58. The +5 lap through 1 has no wave. The ordinary trivial
cycle has none either. The [factory](FAMILY.md) varies b between
instances and each periodic instance fails injectivity. There is no
cycle exclusion or sign separation.

## New primes in a long odd run

R9, Astra. [WaveSupport.lean](WaveSupport.lean) works with x+1=2^k m,
y_j=T^j(x), and 0 ≤ j ≤ k, including the endpoint. Maximality is
unnecessary. The exact identity y_j+1=2^(k−j)3^j m implies that a common
divisor of y_i and y_j for i<j divides 3^(j−i)−2^(j−i) (`shared_gap`).
This part is unconditional.

Under `Diophantine.ABC 3 B`, every positive R supporting all prime
factors of y_j satisfies

    2^(3k) ≤ B (6R)^4 m

for x>0 (`wave_budget`). Apply abc to y_j and 1, using 6m for the
support of their sum, then cancel m³. Let B ≤ 2^b and m ≤ 2^k. For
any positive exclusion product R ≤ 2^a, if

    b + 4(3 + a + r(r+1)) < 2k,

then **every position** has a prime outside R absent from all other
positions at distance ≤ r in this run (`isolated_prime`). Indeed the
product of the first r power differences is at most 2^(r(r+1)).
Adjoining it to R still falls short of the support budget. The Std
proof uses the elementary divisor definition of primality. Setting
R=1 and r=j gives `fresh_prime`, a new prime relative to the entire
preceding part of the run. The two-sided result allows any window of
r+1 positions, even at the end of the run.

[Finite controls](../scripts/wave_support.py) use x=2^k m−B' for
translations B'=1,−1,5, k=16,32,64,128 and m=1,3,2^k−1. For each
translation all 732 positions have a prime outside 6|B'| times the
first floor(√k/2) gap factors. These are direct gcd tests, independent
of the unknown abc constant. In the signed calculation the common
divisor divides B' times the same power difference. Even ordinary
finite runs from 2^k−1 pass. For cycles the statement is local to
one run and permits reuse around the lap. For escape neither the
cofactor bound nor arbitrarily long runs follow from injectivity.
There is no conflicting upper bound on the available primes.

## Whole-run support

[WaveUnion.lean](../optional/sieve/Sieve/WaveUnion.lean) (optional Mathlib)
counts overlap without a bound on m. Write yᵢ = run x i, x+1=2^k m,
x>0 and n≤k. If R>0 contains every prime in y₀,…,yₙ, then
`wave_overlap` gives unconditionally

    ∏ᵢ rad(yᵢ) ≤ R · 3^(n²).

For each prime p take the smallest d in [1,n] for which p divides
3^d−2^d, using n+1 if none exists. Positions sharing p have distinct
quotients on division by d, so at most floor(n/d) copies remain after
the one covered by R. For each d the product of primes charged there
divides 3^d−2^d. Thus the extra copies cost at most 3^n per gap.

The [script](../scripts/wave_support.py) checks every prefix for k=3,…,12,
m=1,3,2^k+1 and gcd(m,B')=1. All 255 ordinary, 255 mirror and 237
+5 tests pass. Coprimality removes the factor B' from the signed gap
bound here. For +5 it matters because a factor 5 could otherwise persist.
This estimate alone excludes neither a cycle nor escape.

Under the explicit hypothesis `Diophantine.ABC 1 B`, `wave_union` gives

    (x+1)^n ≤ (36B)^n · (R · 3^(n²))^4.

Apply abc to 3yᵢ+1=2yᵢ₊₁ at each of the n odd steps. The left side
of each bound dominates x+1. The right side uses 6 times the two
radicals for support. Multiplying counts each radical at most twice
before squaring. Combining with the overlap theorem and using 3≤4
gives `wave_union_large` for every l:

    36B · 2^(8n+4l) ≤ x+1   implies   2^(nl) ≤ R.

In particular l=n gives a quadratic exponent without bounding m.
For k large relative to log₂(36B), take n about k/12 with enough
slack for the constant. This is a lower bound for the product of
distinct primes, not their number. The same finite controls satisfy
the displayed product inequality even with the benchmark B=1.
This computation says nothing about the global abc constant. In the
mirror and +5 maps the adjacent identity changes, but these tests
show no separation. A cycle could draw the required primes from one
lap and reuse them. Escape need not contain arbitrarily long odd runs,
and no upper bound conflicting with this supply is known.

## Prime powers in an odd run

See also [exact prime reuse between odd phases](PRIME_REUSE.md). It
keeps the fixed additive correction for arbitrary finite odd-phase
chains and records the resulting divisor constraints.  At a cycle minimum,
[four odd phases](SUPPORT_WORDS.md) force four distinct odd primes
by the private-power argument and a finite descent check (paper result).
[An alternative extremal cycle analysis](EXTREMAL_PRIMES.md) combines those
constraints with the cycle exponent budget to exclude a lap supported
on only `2,p,q` (paper bookkeeping with checked arithmetic lemmas).

R27. [WavePowers.lean](../optional/sieve/Sieve/WavePowers.lean) works
without abc. If x+1 = 2^k m with k ≥ 2, the k+1 values from x through
the endpoint of the k odd steps have at least ⌈k/6⌉ distinct prime
divisors in their union (`whole_wave_count`). The run need not be maximal.

Here is the saving over counting radicals alone. Write yᵢ = run x i,
0 ≤ i ≤ n ≤ k, and L = lcm(y₀,…,yₙ). Then `wave_divides` gives

    ∏ᵢ yᵢ ∣ L · ∏_{d=1}^n (3^d − 2^d).

For each prime power pᵉ appearing in the values, let a be the **first**
index where it occurs. L pays for that occurrence at level e. Every
later occurrence j costs one factor p at the same level in the gap
factor for d = j−a, by `shared_gap`. These gaps are distinct for fixed
p and e. Summing over levels gives the valuation inequality for p.
The first index can change from one level to the next.

For x > 1 and x ≥ 4^n, all the values lie between x and 2^n x. If r
primes occur, their highest powers each cost at most 2^n x in L.
The gap product is bounded by 2^{n(n+1)}. Hence

    x^{n+1} ≤ (2^n x)^r · 2^{n(n+1)}.

Squaring and using 2^{2n} ≤ x gives n+1 ≤ 3r (`wave_prime_count`).
Take n = ⌊(k−1)/2⌋, so 4^n < 2^k ≤ x+1 and k ≤ 2(n+1).

**Keeping the growth of the wave.** [WaveQuarter.lean](../optional/sieve/Sieve/WaveQuarter.lean)
improves this to ⌈k/4⌉ primes among the first k values alone
(`whole_wave_quarter`). Put n = k−1. For 1 ≤ i ≤ n,

    2^i yᵢ = 3^i x + (3^i − 2^i) ≥ (3^i − 2^i) x.

Multiply these inequalities and include y₀ = x. The positive gap
product appears on both sides after applying `wave_divides`, so
cancelling it gives x^k ≤ F L with F = ∏_{i=1}^n 2^i.
Now 2^n ≤ x, so F² = (2^n)^k ≤ x^k. Each yᵢ ≤ 2^n x ≤ x², hence
L ≤ x^{2r} where r counts primes among these k terms. Squaring gives
x^{2k} ≤ x^{k+4r}, and x > 1 gives k ≤ 4r.

For the mirror the exact formula has a minus sign on the gap.
Replacing x by x−1 in the lower bound still gives (x−1)^k ≤ F L.
For +5 the lower bound holds with x when x > 1, subject to the gap
divisibility condition below. For k = 2,…,12 and m in {1, 3, 2^k+1}
with gcd(m,b) = 1 and x = 2^k m − b > 1, direct integer checks of
gap divisibility and these scaled lcm bounds passed all 33 ordinary,
33 mirror and 29 admissible +5 cases.

**Controls and scope.** For the odd branch (3y+b)/2 the common divisor
divides b(3^d−2^d). The same gap argument works for the mirror b = −1
and for b = 5 when 5 does not divide m, since then no value is divisible
by 5. When 5 divides m a persistent factor can occur. For example
x = 35, k = 3, m = 5 gives 35, 55, 85, 130. The ordinary gap product
does not cover the excess factors of 5. These comparisons are informal.
On a cycle the bound constrains the prime support of a lap containing
such a run. On escape it applies separately to each run. Escape alone
has not been shown to force unbounded run lengths, and the bound gives
no contradiction even for very long runs.

For a numerical check, take k from 3 through 12, m in {1, 3, 2^k+1}
coprime to b, and yᵢ = 2^{k−i}3^i m − b. Checking the divisibility
above on every prefix passed 255 cases each for +1 and −1 and 237 for
+5. All these full runs also satisfied the k/6 count.

## Exclusive primes in arbitrary windows

[Exclusive.lean](Exclusive.lean) (R21, Std). Choose either zᵢ = run x i
at odd inputs, or zᵢ = 2·run x i+1 at every input. Select those positions
in [0,N]. For each selected i choose a positive exclusion product Aᵢ≤R.
Under the explicit hypothesis `Diophantine.ABC 1 B`, put

    D = R · 3^(N(N+1)),     H = 2^N B (6 D · 3^N · D)².

For positive x with z₀>H (using the formula even if 0 is unselected),
**all but at most one** selected position have a prime factor absent from
Aᵢ and every other selected value. This is the pairwise disjunction
`exclusive_pair`. The cost permits N of order √log x for fixed B,R.
No restriction on the parity pattern or on a starting cofactor is needed.

Indeed for i<j selected, the shifted affine identity reads
2^(j−i) zⱼ = 3^a zᵢ + K with 0<K≤3^(j−i). The gcd divides K.
For each i, multiply Aᵢ by the gcds with the other selected values.
This costs at most D and supports zᵢ if i is exceptional. For two
exceptions, apply `Diophantine.powers_supported` to the identity.
After cancelling the gcd with K, abc gives 2^(j−i) zⱼ ≤ B(6 D K D)².
Since z₀≤2^i zᵢ, this contradicts the height condition.

**Sharpness (Lean, unconditional).** Even Aᵢ=1 cannot remove the
exception. For x=29^(8t+2), x is odd and run x 4 is an odd multiple
of 29 (`odd_exception`). For 2x+1=9^(t+1), the first two steps halve,
and 2·run x 2+1 is divisible by 3 (`shifted_exception`). Both families
have arbitrarily large starts.

**Controls.** [The script](../scripts/exclusive.py) tests 201 windows
per translation and choice of z at the numerical benchmark B=1, R=30,
Aᵢ=30−i. Only three shifted ordinary windows had a miss, one each.
The mirror and +5 also pass. With odd translation b the odd-input
offset scales by b. For shifted values the even kick stays 1 and
the odd kick becomes 2b−1. The offset is still odd, but may be
negative for the mirror or require a larger bound for +5. The ordinary
Lean constants use positive unit kicks. No separation follows.

**Escape.** `exclusive_escape` applies to every sufficiently late window
for fixed N,R. No mechanism forcing two exceptions is known.
**Cycles.** Two visits to one residue of the period can repeat the entire
value. A window spanning such a pair must obey the height bound if both
are selected. This weak size restriction allows long cycles.

## Whole-cycle prime supply

R23, [CycleSupport.lean](../optional/sieve/Sieve/CycleSupport.lean)
(optional Mathlib). All lower bounds here use `Diophantine.ABC 1 B`.
Let H(N,R)=`exclusiveCost B N R` as above, R positive. Count only
**distinct** primes. At each selected position form the product of
the primes unique to that position in the window. If two products
were ≤R, we could use each as its own exclusion product in
`exclusive_pair`. Therefore all but one exceed R. These products
involve disjoint sets of primes. With s selected positions,
`pool_size` forces at least s−1 primes and a product ≥(R+1)^(s−1),
provided z₀>H(N,R).

* **Cycles.** Write m for a positive minimum and take m>H(2n+1,R).
  In 2n+2 steps at least n+1 inputs must be odd, since an even step
  halves and an odd step at most doubles. Thus `minimum_support`
  forces at least n primes among the actual orbit values in one lap,
  with product ≥(R+1)^n. The window may wrap. No period lower bound
  is assumed. For shifted values `shifted_lap` starts anywhere at
  2x+1>H(N,R) and gives N primes with product ≥(R+1)^N.
* **Escape.** `escape_supply` takes any n,R and lower time limit and
  gives a later window of 2n+2 states satisfying the actual-value
  bounds. Take a minimum of the tail after crossing the height
  threshold permanently. A single endpoint non-descent suffices.

Taking R=2^(n²) makes log H(2n+1,R) quadratic in n for fixed B,
and gives a product ≥2^(n³). R19 has a better length scale on a
purely odd run. MovingBound gives a stronger exponent per position
for fixed numbers of forms but its constant depends on that number.
Here the same B works for all window lengths. No upper estimate
from cycle closure or from escape contradicts these lower bounds.

[Finite controls](../scripts/cycle_support.py) check primitive cycles
with minima ≤500 and periods ≤200 for b=1,−1,5. All nine found are
below even the n=1, B=R=1 benchmark. The mirror lap from 17 has
nine actual primes and the +5 lap from 347 has 24. These small
examples do not test the conditional lower bound at large heights.
For odd b=3^t the nonprimitive lap b,2b has just two primes at
arbitrarily large heights. Thus a bound uniform in translation
without a primitivity restriction would fail. In the actual-value
affine identity the offset acquires the factor b. It cannot be
bounded by the ordinary gap cost independently of b.

## Unconditional prime counts

[PrivatePowers.lean](../optional/sieve/Sieve/PrivatePowers.lean) (R25,
optional Mathlib). Keep the selection of R21. If z₀>2^N·3^(N²),
every selected value exceeds 3^(N²). Multiply its gcds with the other
selected values. There are at most N factors, each at most 3^N by
`window_gcd`. Hence the value cannot divide this product. Some prime
power dividing the value must fail to divide the product. That power
therefore divides no other selected value (`unique_power`). Two
positions cannot use the same prime, since the smaller power would
divide both. This proves `prime_count`, without any abc hypothesis.

* **Cycles.** At a minimum m>2^(2n+1)·3^((2n+1)²), at least n+1
  different primes divide actual values in one lap (`minimum_count`).
  For 2x+1>2^N·3^(N²), at least N+1 primes divide the shifted values
  on the lap (`shifted_count`).
* **Escape.** `escape_count` gives arbitrarily late windows of 2n+2
  actual values with at least n+1 primes. It uses tail minima.
* **Limits.** The same prime can recur elsewhere with smaller exponent.
  This proof gives neither R21's exclusive primes nor R23's radical
  product estimate. A prime-rich cycle or escaping orbit is consistent
  with the count. The [finite controls](../scripts/exclusive.py)
  check the gcd nondivisibility at all 8,273 selected positions,
  including the three shifted positions that missed the stronger
  exclusion test. The mirror and +5 controls pass as well.

## Dyadic prime count

R26, [DyadicSupport.lean](../optional/sieve/Sieve/DyadicSupport.lean)
(optional Mathlib). This count is unconditional. Write N=2^k, use
indices 0 through N−1, and put X=z₀. Let s count selected positions
and let r count distinct primes in the full window or in a complete
period. If X≥4^N and 3^(kN)≤X^d then `dyadic_count` gives

    s ≤ 2(d+2) r.

For a fixed prime p put f(i) equal to the full p-part of zᵢ on
selected positions and 1 elsewhere. For i<j, the smaller of f(i)
and f(j) divides the gcd when both are selected, hence is at most
3^(j−i). Split the window into halves recursively, retaining the
larger representative of each pair. The discarded representative
costs at most 3 to the power of the interval length. Each of the k
levels costs at most 3^N, and the final representative is ≤2^N X.
Thus the product of selected values is at most (3^(kN)·2^N X)^r
(`dyadic_product`, `volume`). Each selected value has square ≥X
since it is ≥X/2^N. Comparing and cancelling powers of X gives the
claim.

* **Cycles.** At a cycle minimum m≥4^N, at least N/2 positions are
  odd. Taking d=k gives N≤4(k+2)r for actual primes in one lap
  (`dyadic_minimum`). Informally, taking the largest dyadic N≤log₄ m
  gives r of order at least log m / log log m for large m. This
  improves R25's count but does not assign a prime to each position.
  By `tall_min`, m ≤ t^16 on a cycle with t steps, so the cycle cases of
  R23, R25 and R26 admit only windows with N = O(log t). For realistic t,
  R25 forces the larger count
  ([cycle scope](ASSESSMENT.md#cycle-scope-of-the-window-prime-counts)).
* **Escape.** For any fixed dyadic length N, take a sufficiently late
  tail minimum so d=1 works. `dyadic_escape` gives N≤12r in
  arbitrarily late windows. R25 gives a larger count at a larger
  height threshold. Neither forces the prime supply to run out.
* **Controls.** [The script](../scripts/dyadic_support.py) tests
  k=1,…,4 and x=4^N+j for 0≤j<8 with both selections and b=1,−1,5.
  All 192 windows pass the count and all 2,204 prime instances pass
  the product comparison. The signed gaps still depend on b, as in
  R21. No separation follows from the samples.
