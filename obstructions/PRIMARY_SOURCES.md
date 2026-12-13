# Primary-source follow-up and formalization targets

2026-12-13. Companion to LITERATURE.md and STRATEGY.md. These are proof
reconstruction notes, not Lean-checked results. Published results and
proposed extensions are distinguished below.

## Accessible sources

- Lagarias, *The set of rational cycles for the 3x+1 problem*, Acta
  Arithmetica 56 (1990), 33–53, DOI 10.4064/aa-56-1-33-53.
  [Readable scan](https://scispace.com/pdf/the-set-of-rational-cycles-for-the-3x-1-problem-4hbpmshqms.pdf)
  (two printed pages per PDF page, first printed page 33 is on the right).
  [Publisher](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/en/publishing-house/journals-and-series/acta-arithmetica/all/56/1/106574/the-set-of-rational-cycles-for-the-3x-1-problem).
  All printed pages inspected visually.
- Belaga–Mignotte, *Embedding the 3x+1 Conjecture in a 3x+d Context*,
  Experimental Mathematics 7 (1998), 145–151.
  [Accessible PDF](https://emis.de/ft/51923). Sections 3–4 inspected.
  The bibliography's 1999 dating is not the printed volume year.
- Tao, [Collatz, Littlewood–Offord and powers of 2 and 3](https://terrytao.wordpress.com/2011/08/25/the-collatz-conjecture-littlewood-offord-theory-and-powers-of-2-and-3/),
  2011, main post inspected.
- IMPORTANT: an independent project already records a detailed audit and
  claims formalization of much of Lagarias 1990:
  [collatz-workbench audit](https://github.com/KokunoYumeto/collatz-workbench/blob/main/collatz_reconstruction/qa/LAGARIAS-1990-F009-rational-cycles-audit.md).
  See also [catalog](https://collatz-lab.org/papers/).
  Inspect its actual Lean code, license and theorem dependencies before
  duplicating work or claiming novelty of formalization. I did not check
  that project's kernel or build. [Collatz literature formalization catalog](https://ccchallenge.org/)
  is another useful index.

## Lagarias: what the original establishes

Use repository notation t = length, a = weight, C = correction, D =
2^t - 3^a, b = D/gcd(D,C) for positive returns.

Theorem 2.1 / Cor. 2.1a (pp.36–37): rational fixed points for every
nonempty parity word; uniqueness of correction at fixed weight.
For direct injectivity, the valuation at 2 locates the first 1; subtract
its term and repeat. At fixed length the trailing zeros are determined.
Cor. 2.1b: an escaping orbit cannot have eventually periodic parity.
The orbit/word rotation correspondence yields the primitive necklace
identity sum_{d|t} d I(d) = 2^t and Möbius inversion (p.38).
Use least period versus displayed return carefully.

Theorem 3.3 (p.43): for every epsilon>0, infinitely many b have more
than b^(1-O(1/log log b)) primitive cycles of period <= (1+epsilon) log_2 b.
The proof groups balanced words by their reduced denominator; its
ingredients for a local reconstruction are:
1. Take length 2n, weight n, D=4^n-3^n. There are binom(2n,n) words.
2. Every word realizes one positive primitive start for a divisor b|D,
   and each cycle contributes at most 2n starts. Group by b, giving a
   guaranteed fiber of at least binom(2n,n)/tau(D) starts.
3. tau(D)=D^o(1), so the winning fiber has 2^(2n-o(n)) starts.
4. To establish b=2^(2n-o(n)), use the numerator concentration bound
   from Theorem 4.1 (below). In this balanced construction D is already
   comparable to 2^(2n); no Baker bound is needed for this restricted
   family. For arbitrary weights, the paper uses a lower bound from
   linear forms in logarithms.
5. The positive cycle count follows by dividing by 2n.

Use 2n, not n, for the number of phases in step 2: the printed proof
has an apparent factor-two / period typo; it does not affect the
asymptotics. Logs are base 2 in the cycle-length bound.
The theorem gives no prescribed residue of b, and balanced words
do not force a uniformly high normalized minimum.

Theorem 3.4 (p.44) already gives a padding construction fixing the
numerator and the minimum: append many zeros in multiples of the
multiplicative order of 2 modulo the numerator (which must be odd;
rotate to an odd start if needed). The gcd with D is preserved. The
first odd step grows with b, the remaining old steps cannot undo
arbitrarily large growth, and the final halvings end at the fixed
start. Thus compare Pump carefully with this classical construction;
the residue constraint and ability to choose the minimum are the
remaining distinctions, not padding itself.

Theorems 3.1–3.2: some arbitrarily large parameters have no short
primitive return, and any primitive return for these parameters
requires enormous cancellation. For the first use the product of
all |2^i-3^j| with 1<=j<=i<=t (log of product O(t^3)); every parameter
having a return of length <=t divides this product. LCM growth gives
parameters with minimum period Omega(b^(1/3)). The second uses a
Baker-type lower bound on D. These are good complementary adversaries.

### Formalize a finite, elementary numerator concentration lemma first

Theorem 4.1 (pp.47–48) motivates the following safe version, avoiding
endpoint constants in the print:

For q coprime to 3, 0<=m<=t, 3^m<=q, any residue r, at most
(m+1)*2^(t-m) words of length t satisfy C(w)=r mod q.

Split w=u++v, |u|=m. For fixed v and fixed weight of u, the
concatenation formula is C(w)=3^count(v)*C(u)+2^m*C(v).
Multiplication by 3^count(v) is invertible modulo q. The elementary
bound 0<=C(u)<=3^m-2^m<q makes congruence determine C(u) exactly.
Fixed weight injectivity determines u. Sum over m+1 weights and 2^(t-m)
suffixes. Take m=min(t,floor(log_3 q)) to obtain the power-saving
bound O((t+1)2^t/q^log_3 2) when q<=3^t; above that range use m=t.

This is a good self-contained Std/Mathlib target: no analytic number
theory. It can replace the large-modulus counting step in the balanced
Lagarias construction and may be useful for A5.

Theorem 4.2 (pp.48–50) is a more refined small-modulus concentration
argument: slide a window of length approximately log_2 q - 2 log_2 t.
If one window has C(window)<q, apply the same injectivity after fixing
the exterior and window weight (2 also must be a unit mod q).
If every window is oversized, a weighted sum of window corrections
forces a suffix with odd density >= phi=log_3 2. Bound that exceptional
set by a binomial entropy tail. This gives polynomial(t)*2^t/q for
q<=2^(alpha_c t), alpha_c=(1-H_2(phi))/(2-H_2(phi)) approximately .04766.
Use conservative polynomial constants: the displayed theorem and the
last displayed estimate differ (2t^4 vs 4t^4); check rather than copy.
Theorem 4.3 sums the concentration estimates over possible weights
and divisors to bound counts of short primitive cycles.

The Equidistribution Conjecture in section 4 is NOT proved:
polynomial(t)*max(1,2^t/q) for all q coprime to 6. Do not confuse an
upper concentration bound with a lower bound on a particular residue.

## Proposed extension: high normalized minima plus stronger counts

This is a direct reconstruction combining the published pigeonhole
idea with Family.normalized's floor argument, not a novelty claim.
For fixed L choose arbitrarily large t,a with
0 < D and (3L+1)*D <= 3^a, so a/t tends to phi.
All words of this weight have all rotated corrections >= 3^(a-1)
and consequently every positive primitive realization has min > L*b.
Group the binom(t,a) words by b|D. One b has at least
binom(t,a)/(t*tau(D)) distinct primitive cycles.
The entropy exponent is H_2(phi) about .949955 in t. Since D<=2^t
and tau(D)=2^o(t), this gives >=2^((H_2(phi)-o(1))*t) cycles,
hence >= b^(H_2(phi)-epsilon) for large t. The winning b tends to
infinity by the concentration lemma above: to get D=2^(t-O(1))
choose the ratio 2^t/3^a in a fixed open interval strictly above 1
and below 1+1/(3L+1), via irrational rotation. For q=D/b with b
bounded, the concentration exponent is at most 1-phi, less than
H_2(phi). More generally comparison gives a positive exponential
lower bound on b. This does NOT establish b=2^(t-o(t)) here.

For a fixed prefix u, replace binom(t,a) by
binom(t-|u|,a-count(u)); the exponent is unchanged for fixed u.
The winning b may depend on u. For linearly growing prefixes count
the remaining completions explicitly; do not exchange the quantifiers.
Neither the prescribed residue of b nor one b for all prefixes follows
by pigeonhole. These are exactly the useful extra strengths of A5.
A finite exact version with tau(D) and a binomial coefficient is the
first formalization target; asymptotics can be a separate project.
For normalized minima with an arbitrarily large L, choose t separately
for each L; no fixed b with infinitely many cycles is implied.

## Belaga–Mignotte 1998

Prop. 3.6–3.11 (pp.148–149): accelerated odd-to-odd gap encoding,
rotation gives the actual return and least-period criterion, and all
admissible gap words can be realized by choosing d=2^p-3^k.
This directly overlaps Family/rotation results.
Theorem 3.14 (pp.149–150): finite number of k-periodic points for fixed
d and fixed odd-step count k. For a positive cycle minimum n the
proof bounds n < d*k^C*(3/2)^(k-1), from the affine return, maximal
correction with ones packed at the end, and Baker–Wüstholz separation.
The useful explicit upper bound on the number of cycles with <=k
odd terms is obtained by summing bounds on their distinct minima
(or simply using a common maximum for k). It is linear in d times
an exponential/polynomial in k, not d raised to a power proportional
to k. Formalize the elementary correction maximum and a conditional
separation hypothesis separately. The printed final geometric bound
appears unnecessarily loose; derive a safe bound directly.
Section 4 also constructs a two-to-one map on positive odd integers
coprime to 3 which compresses the original dynamics; possible reusable
termination reduction, not a proof of termination.

## Tao 2011

The main post's Propositions 6–7 explicitly use independent unit
increments in correction sums, closely related to A5 pair swaps.
The first is elementary: for a nonempty proper subset S of Z/qZ,
adding a generator that is a unit must enlarge S. Iterating yields
at least min(q,d+1) distinct sums for d independent binary choices.
This is a useful finite formalization. The second uses Fourier
concentration of geometric-type generators, but is labeled an informal
sketch. It argues that avoiding zero forces exponential separation of
powers; Baker already gives a stronger separation. It does NOT prove
the lower-bound sieve for prescribed reduced denominators in A5.
The post explicitly notes the obstacle when q exceeds the cube volume.

## Suggested order

1. Inspect external formalization before claiming any priority.
2. Fixed-weight injection, finite concentration, denominator fiber
   counting, phase-to-cycle conversion.
3. Recover Lagarias balanced count (finite and then asymptotic).
4. High-minimum/prefix fiber count (finite and then asymptotic).
5. Preserve A5's stronger quantifiers and look for improved exponent
   via larger blocks or a hybrid sieve/counting approach. Do not assume
   pigeonhole controls the winning denominator's residue class.
6. Formalize the sliding-window concentration and conditional
   Belaga–Mignotte minimum bound, if not already available.

No Lean execution or independent novelty certification was performed
for these notes. Existing Lean code was not changed.

## Verification notes (second session, 2026-12-13)

**External formalizations, checked.**

- collatz-workbench (KokunoYumeto): the Lagarias file is a careful
  *paper* audit, not Lean. Its only Lean (`GeneralizedResidueItinerary`,
  Mathlib v4.31) counts residue itineraries of generalized maps over
  ZMod. The repository has **no license**, so do not copy code.
- Merle stack, [Zenodo 10.5281/zenodo.24041065](https://doi.org/10.5281/zenodo.24041065),
  **CC BY 4.0**, Lean 4.34 / Mathlib v4.34. From the inspected statement
  files (`lagarias1990/Lagarias/*_Enonces.lean`), it proves the following
  with no sorry:
  * Lagarias 1990 Thm 2.1, Cor. 2.1a (fixed-weight injectivity), 2.1b,
    the Q[(2)] denominator facts, (4.4), (4.5), (4.8);
  * Thm 3.1 (with 6/5 unconditionally, 5/4 under a named PNT hypothesis)
    and Thm 3.2 (under a named Baker–Fel'dman hypothesis);
  * Thms 3.4, 3.5, 4.1 (with the repaired core `cntRes n M r ≤
    (m+1)2^(n−m)` when 3^m ≤ M) and 4.2 (constant 4n⁴).
  * Out of scope there: **Theorem 3.3 (the cycle count) and 4.3**.
  * The same stack proves Halbeisen–Hungerbühler 1997 and Steiner's
    1-cycle theorem, the latter without hypothesis in `logs23/`.

  Its conventions are `C v` and `d v` over ℤ and ℚ, so reuse needs a
  bridge to `Family.correction`. CC BY permits adaptation with
  attribution. We have not built it.
- ccchallenge.org lists Lean formalizations, mostly AI-assisted and
  mostly unaudited: Böhm–Sontacchi (tcosmo, "audited"), Eliahou 1993,
  Hercher 2023, Tao 2022 (three entries, partial), Lagarias 1990 (Merle).
  Simons–de Weger, Steiner 1981, Everett and Applegate–Lagarias have
  none.

**Consequences for our queue.**

- Do not re-prove Lagarias 4.1/4.2. If a concentration bound is needed,
  bridge to the Merle statement or reprove the short core (a few dozen
  lines with `Fiber.correction_inj` and `Pump.correction_append`).
- Theorem 3.3's pigeonhole is now ours in finite form, combined with high
  minima and a prefix: `SieveProof.fiber_count`.

**Checks of the reconstruction above.**

- The high-minimum condition (3L+1)D ≤ 3^a is exactly the hypothesis of
  `Family.high_cycle`. Confirmed in `Fiber.realize_reduced`.
- The concentration comparison for the winning b is right in exponent: a
  fiber with b ≤ β needs (D/β) | C. With 3^m ≤ D/β, at most
  (m+1)2^(t−m) words qualify, with m ≈ φt. That is 2^((1−φ)t+o(t)) words
  against the 2^((H₂(φ)−o(1))t) words of weight ≈ φt. So the winning b
  grows exponentially. It is not shown to be 2^(t−o(t)).
- "Theorem 3.4 already gives padding": right, and Merle proves it. Pump's
  remaining distinctions are b ≡ 1 mod M and the certified unique
  minimum (`Pump.certificate`).
- Belaga–Mignotte's year: the printed volume says 1998, the bibliography
  1999. Both refer to Exp. Math. 7(2).
