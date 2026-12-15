# A repeated parity block tests two values of the inverse series

**Paper theorems (PR #174).** No Lean certificate. The asymptotic steps
rely on the p-adic Subspace Theorem and are ineffective. The submission's
finite checks were not reproduced here: coding identities for 8,190 words
of length ≤ 12 and 458,748 cut pairs. They test only the algebra.

## Notation

T halves even inputs and sends odd x to (3x+1)/2. Let w be an infinite
binary word with limiting one-frequency p. Put a_t = Σ_{j<t} w_j,
λ = log₂ 3, α = 1/λ and

    g_t = 3^(a_t)/2^t,
    S_t = Σ_{j<t, w_j=1} 2^j/3^(a_j+1),
    X = −lim S_t in Q₂.

For p > α let S = lim S_t in R. The sign in X is intentional, and the two
limits need not agree even up to sign. For an integer orbit X = x by
prefix congruence. When the real normalized height C = lim T^t(x)/g_t
exists, C = x + S.

A **long repetition** at scale j consists of starts i < j with identical
next ceil(εj) bits, for a fixed ε > 0. The two copies may overlap.

## Results

1. **Transcendence.** Suppose w is not eventually periodic and has long
   repetitions for unbounded j. If p ≤ α, then X is transcendental. If
   p > α, then at least one of X and S is transcendental.
2. **Integer orbits.** X = x is rational. So for an integer orbit that is
   not eventually periodic (a hypothetical escape), and for p ≤ α, there
   are no long repetitions at unbounded scales. For p > α with C
   algebraic, the longest agreement among distinct starts up to N is o(N).
   Moreover the minimum Hamming distance on the next ceil(εN) bits tends
   to infinity.
3. **Prime-power divisors.** Take p > α and C algebraic. Fix a finite
   prime set P and r. In every nonzero integer combination of at most r
   states at times ≤ N, with coefficients of log size o(N), the P-part
   has log size o(N). Differences of states and small shifts are included,
   with time zero included as a state. So one family of exponentially
   large prime-power divisors of such combinations forces C to be
   transcendental.
4. **Full suffix.** Suppose liminf a_t/t > α and C is algebraic. Then some
   suffix of the orbit is Full in the sense of
   [observations](../../obstructions/observations/OBSERVATIONS.md), via
   `full_iff` in
   [Ceiling.lean](../../obstructions/observations/Ceiling.lean).

Items 2–4 are conditional restrictions on a hypothetical escape. Nothing
gives a reason for C to be algebraic.

## 1. Two readings of the same correction

Put B_t = g_t S_t. It is a dyadic rational with an O(t+1)-bit numerator
over 2^t. In Q₂,

    X_t = B_t + g_t X = −Σ_{j≥t, w_j=1} 2^(j−t)/3^(a_j−a_t+1).

X_t is a 2-adic integer of parity w_t, and
2X_(t+1) = 3^(w_t) X_t + w_t. So k bits of the tail determine
X_t mod 2^k, and equal values X_t force equal infinite tails.

At the real place put s = S if p > α and s = 0 otherwise. Then

    max_{0≤t≤N} |B_t − s g_t| ≤ 2^o(N).                          (1)

We have log₂ g_t = δt + o(t) with δ = λp − 1. If δ > 0, bound the tail
sum geometrically for any 0 < η < δ. If δ ≤ 0, bound the prefix terms by
2^(δ(t−j)+o(N)). No real convergence is needed at δ = 0.

## 2. A small linear form at 2

Assume X and s are algebraic. Fix r. Take integers c_l with
log(1+|c_l|) = o(N) and dates t_l ≤ N. Then

    Y = Σ_l c_l X_(t_l) ≠ 0  ⟹  v₂(Y) = o(N).                    (2)

Suppose instead v₂(Y) ≥ εN along a sequence. Put D = Σ c_l B_(t_l) and
G_l = c_l g_(t_l). These are S-integers for S = {∞,2,3}, of height 2^O(N),
with ∏_v |G_l|_v ≤ 2^o(N) and |G_l|₂ ≥ 2^(−o(N)).

* **Stabilize.** Diagonalize so that every fixed rational relation among
  the coordinates eventually holds or eventually fails. Choose a basis of
  the G-sequences, modulo eventual relations, from the G list itself.
* **D independent.** Use D together with the basis. At ∞ replace the D
  row by D − sΣG_l, which is ≤ 2^o(N) by (1). At 2 replace it by D + XΣG_l,
  of norm ≤ 2^(−εN). Since |D|₃ ≤ 1, the product of the form values is
  exponentially small. The Subspace Theorem then gives a recurring fixed
  rational relation, which is a contradiction.
* **D dependent.** Then Y is a fixed algebraic form on the basis at 2 with
  some nonzero coefficient. Replace that coordinate's 2-adic row by Y, and
  the same contradiction follows. In dimension one this is the lower bound
  on |G|₂ directly.

Applying (2) to X_j − X_i with N = j gives result 1. Add a constant
coordinate 1 and a small integer shift in D, kept out of the slope sum.
This also excludes proportional agreement with a moving rational start of
odd denominator and log height o(N), unless the state equals it.

**Hamming distance.** Boundedly many mismatches leave an exact run of
linear length between two starts that are O(N). A bounded later start would
force equal tails. With a harmonic clock of fixed radius R, linear growth of
log₂(x_i+1) makes the two indices comparable. Under these hypotheses the
positive unique fraction of [local repeats](local-repeats.md) becomes
eventual uniqueness.

## 3. Other primes (integer orbits)

Let Y = Σ c_l x_(t_l) be a nonzero integer, and suppose v_q(Y) ≥ εN for a
fixed prime q. Use the places ∞, 2, 3 and q.

* If Y is independent of the G basis, replace its row at ∞ by Y − CΣG_l.
  The finite-place product of the Y rows is exponentially small by
  integrality, which is a contradiction.
* So Y is a fixed rational combination of basis elements. Suppose some
  participating date is ≥ ηN. Then |G_l|₂ ≥ 2^(ηN), and replacing that
  coordinate's 2-adic row by the integer Y saves 2^(−ηN), again a
  contradiction.
* Hence all participating heights, and therefore Y, are 2^o(N), which
  contradicts v_q(Y) ≥ εN. Sum over q ∈ P.

## 4. Upward crossings and the Full suffix

If liminf a_t/t > α, then g_t ≥ 2^(ηt) eventually and

    0 < C − x_t/g_t = S − S_t = O(2^(−ηt)).

Let U_t be the least power of two strictly above x_t. Suppose a forward
multiplier from x_t takes the normalized value above U_t. Since x_n/g_n
increases to C, this gives x_t/g_t < U_t/g_t < C. Infinitely many such
origins give {2,3}-unit approximations U_t/g_t to C of exponential
accuracy. For algebraic C the Subspace Theorem applied to (U_t/g_t, 1)
excludes this. So a tail satisfies Below at every cut, which is Full by
`full_iff`.

## Controls, scope and open inputs

* **Cycles.** A positive cycle is eventually periodic, with negative
  nominal drift over a lap. The results say nothing about cycles.
* **Escape.** All integer consequences are conditional. They need p > α
  and an algebraic C, or p ≤ α together with long repetitions.
* **Mirror.** The normalized sequence decreases, so the crossing test is
  automatic even on cycles. The algebraic approximation step survives the
  sign change.
* **+5.** The inverse series scales by 5 and the upward argument still
  works. So +1 is not isolated from other positive translations.
* **Open.** (i) Check the Subspace applications: independence of the
  replaced forms at each place, and the stabilization. (ii) A growing orbit
  may have a transcendental C and no long repetitions. Nothing forces
  either hypothesis.
* **Literature.** The inverse series is that of López and Stoll
  (arXiv:2101.12747). Their Theorem 1 is not used, and irrationality is not
  transferred between completions (compare [Envelope](../Envelope.md)).
  Related manuscripts are rStation papers 69 (morphic parity) and 173 (low
  factor complexity). The difference here is that one matching pair at
  sparse scales suffices. No priority claim.
