# Independent eventual labels at distinct multipliers (PR #209)

**Conditional paper argument.** Inputs: Lean Assurance Lab, rStation
paper 355 v1 (manuscript): the scalar estimate and common calendar
(C1356), the grid replacement and long average (C1357), the vanishing
fixed-shift disagreement (C1358), and the existence of the reach-one
density ρ with positive predecessor densities, so 0 < ρ < 1 if Collatz
fails. All are **open inputs**, not checked here. No Lean. The finite
correlation enumeration was **not reproduced**.

T is the shortcut map. Fix distinct positive integers a coprime to 6,
shifts c_a ∈ ℤ, and binary labels b_a with natural density ρ_a and
b_a(Tx) = b_a(x) for large x.

## Statement

For v uniform in [X,2X), also within any fixed progression,

    (b_a(av + c_a))_a → independent Bernoulli(ρ_a)   in law.         (1)

There is no rate. With R = reach 1:

    #{odd v ∈ [X,2X), 3∤v : R(5v) = R(7v) = 1, R(v) = 0}/X
        → ρ²(1−ρ)/3.                                                (2)

So, under the inputs, o(X) failures of R(5v) ∧ R(7v) ⇒ R(v) on any
unbounded sequence of octaves imply Collatz. This covers a missing cycle
basin and an escaping component alike. It strengthens the Ω(X^(1/63))
failure count of [simultaneous-descents](simultaneous-descents.md) §2,
but says nothing about that note's filtered list. For multipliers 3, 9
the odd counts can synchronize, so (1) is not claimed. That case is the
subject of [permanent-words](permanent-words.md).

## Setup

d = log₂(4/3), r_k = ⌊k log_{4/3}3⌋. For U uniform on a compact interval in
(0,∞), let X_l^a(k) = ⌊2^(dl) aU 3^k (4/3)^(−r_k)⌋ and B_l^a(k) =
b_a(X_l^a(k)). Let F^a_{l,s}(k) = k + p_{2(l−s)}(X_l^a(k)) − (l−s), where p
counts odd steps. Take m/100 ≤ q = n−m ≤ m/40 and indices O(√m). D_s
reveals U to ⌊ds + s^0.8/2⌋ binary places. The scalar estimate of C1356
holds given D_s. The key joint claim:

    given D_m, ((F^a_{n,m}(k_a) − k_a)/√m)_a → independent N(0, q/(2m)).  (3)

## 1. No locking near count ties

On a common calendar, the initial integers are ⌊a3^eV/2^b⌋ with a shared
V whose low bits may be replaced by Haar bits up to 2q + O(√m) bits. For
arms A ≠ B at position gap h, with higher state Y and lower state Z,
BY − A3^hZ = u is fixed by exposed data. The signed gap is a martingale
with steps 0, ±1. A hold of length L forces Y ≡ Z mod 2^L, hence
(B − A3^h)Z fixed mod 2^L. Since B ≠ A3^h (distinct multipliers coprime
to 3), this has probability ≤ min(1, 2^(v₂(B−A3^h)−L)), and v₂ = O(1+h).
The expected wait per move is O(1+h), including at h = 0. With O(√m)
visits per site of a simple walk, the expected time at |gap| ≤ H is

    O((H+1)²√m).                                                    (4)

## 2. Vanishing cross variation

After m^(3/4) dates, except with probability o(1): p_Y ≥ h, and gains and
offsets are ≤ m^6. Then |u| ≤ Cm^6 3^h and u ≡ B2^(−j)C_Y mod 3^h. This
leaves ≤ 1 + m^6 2^j/3^h numerators C_Y, each determining one parity word
of weight 2^(−j). So a specified (h, u, orientation) has probability
O(m^7 3^(−h)). In blocks of length L = ⌈(log₂m)^4⌉, blocks at h ≤ 4L cost
o_P(m) by (4). For larger h, each pair of future L-bit words has mass
O(m^13 2^(−2L)), and a sign-product sum exceeds L^(3/4) with probability
≤ 2exp(−√L/2). A union bound gives Σ sign products = o_P(m). By the
martingale CLT, one deterministic start per multiplier per macroscopic
subinterval gives jointly independent Gaussian increments. Nothing is
claimed about two positions on the same arm.

## 3. Conditioning by reverse thresholds

To test (3) against a D_m-measurable weight W with |W| ≤ 1, take K levels
s_j = m + ⌊jq/K⌋ and pass to subsequential limits of the one-interval
maps f_j^a on rational positions. Each f_j^a is nondecreasing (calendar
comparison plus fusion at ties). Each value f_j^a(v) is N(v, σ²) given W
and lower maps. Reverse thresholds R_j^a = sup{v : f_j^a(v) < R_{j−1}^a}
decide forward endpoints almost surely. Without W the reverse increments
are independent (from §2 via mesh rounding of adaptive targets). With W,
telescoping characteristic functions exp(i t·R_j − (K−j)V/(2K)) to
second order costs O(K^(−1/2)) for third moments, and freezing over
√K-groups costs O(K^(−1/4)) for the cross terms. Let K → ∞ and transfer
to orthants.

## 4. Permanent labels

Per family, C1357 (4) replaces the label at level n by a grid label at
level m with error O(1/R). Given D_m, (3) makes the joint probability
E∏_a (P_qB_m^a)(k_a), where P_q adds a floored N(0, q/2). Iterating J
times with ratio 50/51, then n → ∞ and J → ∞, and using C1357 (1)
(normal weights are mixtures of centered uniform intervals), each factor
tends to ρ_a in L². Replacing ⌊a·real⌋ by av + c_a, and passing to residue
classes, uses C1358 and bounded multiplicity.

## 5. Multiplicative decorrelation

Let f be a pattern indicator in (1) minus its limit. Then
sup_g |Σ_{v≤X} f(v)g(v)| = o(X) over multiplicative |g| ≤ 1 (Kátai–Bourgain–
Sarnak–Ziegler). For distinct primes p, q > 3 the lists pa and qa are
disjoint, so Σ f(pv)f(qv) = o(Y) by (1). Under the inputs, the reach-one
label cannot correlate with Möbius or Liouville even if Collatz fails.

## Scope

* **Cycles and escape.** Both enter only through ρ ∈ (0,1). Neither is
  excluded, and no failure count is shown to be small.
* **Mirror and +5.** The hold and offset steps pass, with offset counts
  changed by a unit factor at 3. The label inputs are used only for +1.
  Nonconstant invariant labels (for example visiting a fixed transient
  target) obey (1), so a contradiction needs more than large-input
  invariance.
* **Open.** The paper 355 inputs. Any o(X) bound on failures of (2).
  Counts on the filtered list of [one-comparison](one-comparison.md).
