# Mixed-base digits of small values on distinct segments

**Paper theorems (PR #181).** No Lean. The submission's local tests were
not reproduced here. They covered fixed-total recovery on 97,655 gap words
and negative mates to depth 16 for three maps.

Take N consecutive distinct positive shortcut inputs, with N → ∞. These
can be escape prefixes or least laps. Logs are binary, λ = log 3,
α = 1/λ and H = H₂(α) = 0.94995…. Fix B = 2^a 3^b > 1. Digits are those of
the actual numerals, and word counts allow overlaps. Exceptions are o(N)
for each fixed tolerance.

## Statements

1. **Critical size.** Take X = N^(1/H+o(1)). All but o(N) inputs x ≤ X have
   (1/H + o(1)) log N bits, and every fixed k-digit base-B word has
   frequency B^(−k) + o(1). No ergodicity is needed. Below this size,
   x ≤ N^(1/H−ε) selects only o(N) dates.
2. **Other polynomial sizes.** Suppose the empirical parity processes
   converge to an ergodic ν of entropy rate h, and a positive fraction along
   a subsequence has x ≤ N^D. Then ν has odd probability α, and
   1/D ≤ h ≤ H. Outside o(N) exceptions, each such x contains at least
   (B^(−k)/(h log B) − ε) log N copies of each k-word. At D = 1/h the
   frequencies are uniform.
3. **Balanced ternary.** In case 2 the nonzero weight is
   ≥ (2/(3λh) − ε) log N, which is > 0.4427 log N. In case 1 the weight is
   asymptotic to (2/(3λH)) log N.

There is content only if polynomially small values occupy a positive
fraction, and nothing forces this. The binary case comes from PR #171,
which is not in the reviewed context. The signed weight is related to
rStation paper 272 (manuscript). No priority claim.

## 1. Admissible local laws

Select M ≥ δN dates and put n = log N. **Property (1):** for a fixed
cylinder test E, any injective reassignment of selected dates within
distance Cn sends at most η + K(C,η)ν(E) + o(1) of them (relative to N)
into E.

* **Ergodic case.** Count all dates. The endpoint logs differ by O(n), and
  the harmonic sum controls the corrections, so the odd probability is α.
* **Critical case (shell count).** Let C_l count inputs < 2^l. The source
  x and its negative mate x − 2^l follow one word, and their endpoints
  differ by 3^q. So either the endpoint is < 2^(l−1), or 3^q > 2^(l−1).
  Hence C_l ≤ C_(l−1) + l + Σ_{q>α(l−1)} binom(l,q) = 2^(Hl+O(log l)).
  This is the rStation 186 Lemma 8 shell trick, without a forbidden word.
  Following l ≈ n/H steps, endpoint heights stay ≈ n/H, so q = αl + o(n).
  Words with this q have Bernoulli(α) probability ≥ 2^(−Hl−O(τl)), so
  pattern frequencies are Bernoulli(α) outside o(N) exceptions (residue
  splitting and a bounded-sum inequality). Iterate over blocks, bin time
  into length Ln and drop the first (C+2)n selected dates per bin; this
  gives (1).

## 2. Circle measure

Let P be the empirical law of x/B^d mod 1 over all dates and depths
d ≤ m ≍ n, and O its odd submeasure. A and C push forward under ×2 and
×3. Then (A−I)P = (C−I)O. For a, b > 0,

    Q = Σ_{j<a} A^j O + A^a Σ_{j<b} C^j P                         (2)

is C-invariant, A^a-invariant and dominates P. Summing A^j Q gives a
jointly invariant majorant. The cases a = 0 and b = 0 are handled
separately. For b = 0, restrict to a fixed distance r from the previous
odd date, so that 2^r x = 3y+1. This is possible because long even tails
are rare by (1). Rudolph's ×2,×3 theorem splits the majorant into
Lebesgue and a zero-entropy part, and the zero-entropy part also has zero
×B entropy. As a stationary digit law this is a mixture: fair i.i.d.
digits with mass f, plus a zero-entropy part.

## 3. Block coding

Take m = ceil(log_B X) + 1. The claim is

    log M ≤ m (f h log B + o(1)).                                 (3)

The auxiliary data at depth j are aj future parities and bj backward gaps
(3y_(i+1) = 2^(g_i) y_i − 1), which give x mod B^j by CRT. Code each
d-digit block increment in one of three ways.

* **Without digits:** (h log B + o(1))d bits. The future side uses a
  ν-typical set. The past gaps are read from about λbd preceding parity
  bits, with prefix sums within τd of λi. Exceptional blocks are handled
  through (1) and Markov on distances, at negligible cost.
* **Given the next d digits:** O(τd + log d) bits. The new ternary residue
  fixes the ancestor z mod 3^u, where u = bd. With c_0 = 0 and
  c_(i+1) = 2^(g_i)c_i + 3^i we have c_u ≡ 2^(S_u)z mod 3^u and
  c_u ≤ u3^u2^(2τd). At fixed S_u, c_u determines the gaps (peel 3^(u−1)
  off and take 2-adic valuations), as in
  [ternary-entropy](ternary-entropy.md) §1. So only S_u and a list index
  are needed.
* **Digit side:** the zero-entropy part lies in a list of 2^(τd) words.
  Coding by digits wins there, so the first method is needed on only
  f + o(1) of the blocks. Since the rows are distinct, they need log M
  bits, which proves (3).

## 4. Consequences

The fair component supplies f·B^(−k) of the positions. Padding zeros are
handled with an R-place nonzero test, R → ∞. Balanced-ternary carries
reset on the digits 0 and 2, so each fair digit is nonzero with
probability 2/3. At fair mass one (critical size or D = 1/h) the upper
bounds match.

## Controls and open questions

* **Mirror and +5.** The inverse correction becomes a fixed unit multiple
  mod 3. For +5 the shell count uses the mate x − 4·2^l, which stays
  ≤ −3·2^(l−i). The mirror's negative mates stay negative. So all three
  maps pass and no map is separated.
* **Cycles and escape.** Both enter only through least laps or prefixes,
  under a small-value population hypothesis. Neither is excluded.
* **Related.** [Signed density](signed-density.md) (#182) gives density-one
  NAF and balanced-ternary weights ≥ L^(1−δ) at all heights, conditional on
  an external reciprocal estimate.
* **Strict threshold.** [Entropy gap](entropy-gap.md) (#188): for an
  ergodic limit of mean α and entropy h > 0, only o(N) inputs are
  ≤ N^(1/h+κ(ν)), so D = 1/h in statement 2 is not attained.
* **Open.** Combine the high-digit constraints with low-digit parity drift
  to rule out the critical population. Escape at super-polynomial heights
  is untouched.
