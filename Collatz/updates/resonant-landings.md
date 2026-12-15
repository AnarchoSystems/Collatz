# Short-window first landings and approximation of log₂ 3

**Paper proof (PR #193).** The upper bound is conditional on a preprint
signed passage estimate. The obstruction is unconditional when large
floors are allowed. No Lean. The steps were read here, but the external
estimate and the submission's finite parity checks were not verified.

Logs are binary. T(x) = x/2 for even x and (3x+1)/2 for odd x,
λ = log 3, D = 1 − λ/2 and ‖·‖ is the distance to ℤ.

For an integer floor R ≥ 1, let L_R(x) be the first iterate ≤ R (time 0
allowed), with a separate symbol for never entering. Let P_R(t,w) be the
law of L_R for a uniform integer in [X, (1+w)X), where X = R·2^t and
0 < w ≤ 1. TV is the supremum over events.

## Statement

For each R there is a law μ_R, which is also the natural-density law of
L_R on [1,Z] as Z → ∞. For each fixed w, P_R(t,w) → μ_R uniformly in R.
For a ≥ 1 the following are equivalent:

    (A)  inf_{q≥1} q^a ‖qλ‖ > 0,
    (B)  TV(P_R(t,w), μ_R) ≪ 1/(w t^(1/(2a)))   for all t, R ≥ 1, 0 < w ≤ 1.

With b = limsup log(1/‖qλ‖)/log q, the supremum of the γ for which
convergence is uniform over w ≥ t^(−γ) is 1/(2b). For each larger γ there
are two admissible windows at the same floor whose landing laws are at
TV distance > 0.9. The endpoint case is not decided.

## Input (open)

The signed estimate of Younso, §4.1 (8) (preprint, 2026). On any
interval of 2^h positive integers, Σ p(y) g(T^h y) = O_A(2^h h^(−A)) for
every mean-zero period-3 weight p with |p| ≤ 1 and every |g| ≤ 1. The
submission cites a related signed input from PR #192, which is not in
the reviewed context.

## 1. One-step recursion

Fix an event E and put H(t) = P_R(t,w)(E), s = min(t, log(wX)). Then

    H(t) = (H(t−1) + H(t−1+λ))/2 + O_A(s^(−A)).                     (1)

Even inputs halve onto the window at height t−1. Odd inputs land in the
window at height t−1+λ, restricted to 2 mod 3. Remove the restriction
with the weight (3·1_{2 mod 3} − 1)/2 on blocks of length 2^h,
h = floor(s/2), using g(y) = 1_{L_R(y) ∈ E}. This is legitimate because h
halvings stay above R, so g(T^h y) = g(y). Iterating gives

    H(t) = E H(V_S) + O_A(s(d)^(−A)),                                (2)

where V_j = t − j + λJ_j, J_j ~ Bin(j, 1/2), and S is the first passage to
≤ d. The drift is −D < 0, so each unit strip has bounded expected
visits.

## 2. Upper bound

Put z = t − log(1/w) and F(z) = H(t), and let Ω(u) be the oscillation of
F on [u,∞), uniformly in R and E. Iterating (1) floor(u/4) times from v
and from v+λ gives binomial averages that differ by one index shift, so
|F(v+λ) − F(v)| ≪ u^(−1/2) Ω(u/2) + O_A(u^(−A)). The same holds for unit
shifts. Let q be the largest convergent denominator ≤ M ≤ √u. Any shift
h ∈ [0,1] is jλ − i up to 2/q, with j < q and i = O(M). A residual shift
r changes F by O(|r|/w). Hence

    Ω(u) ≤ C M u^(−1/2) Ω(u/2) + C/(wq) + O_A(u^(−A)).               (3)

With M = c√u, convergence follows for each fixed w. The limits agree
across w: cover [1,Z] by consecutive windows of ratio 1+w, which gives
the density law. Under (A), q ≫ M^(1/a), and iterating (3) gives
Ω(u) ≪ u^(−1/(2a))/w, which is (B).

## 3. Converse: landing phase

Take q with δ = ‖qλ‖ ≤ 1/q, and put t = floor(10^(−10) δ^(−2)),
w = 1/(100q), R = ceil(q log q). Compare heights v = t and v = t + 1/(2q).
Apply (2) down to d = floor((log log q)/20). With probability ≥ 0.99
(Kolmogorov's maximal inequality), S ≤ 10t and
|J_S − t/(2D)| ≤ 200√t. Below d, a fresh integer in the window has fair
first 10d parity bits, because parity words biject with residues. So
it hits the floor within 10d steps with probability 1 − o(1), adding
k ≤ 10d odd steps. Modulo 1,

    q log(L_R/R) ≡ qv + (qλ − round(qλ))(J_S + k) + e,
    0 ≤ e ≤ q log(1+w) + 10qd/R.

Whole time steps vanish modulo 1. The phase therefore lies within 1/16
of qv + (qλ − round(qλ))·t/(2D). The two centres differ by half a turn,
and each law gives mass > 0.97 to its own arc, so TV > 0.9. Comparing
with (B) gives t^(1/(2a)) ≪ q, which is (A).

**Unconditional form.** With R = 2^(20t), the windows themselves have
fair first 10t bits. The actual hit time τ ≤ 10t replaces the stopped
walk, and the log correction is ≤ 10t/R. The same phase computation
shows, without the signed estimate, that (A) is necessary for any
uniform rate (B) towards reference laws that depend only on R.

## Scope

* The obstruction uses growing floors. It does not rule out faster
  convergence at a fixed floor.
* **Mirror and +5.** The phase argument works for any bounded
  translation above a large floor, given the corresponding signed
  estimate. No sign separation.
* Limiting mass on a cycle basin is allowed, and a divergent orbit can
  be invisible in density. Neither cycles nor escape are excluded.
* Related to the first-landing law μ_B used in
  [odd-climb-bypass](odd-climb-bypass.md).
