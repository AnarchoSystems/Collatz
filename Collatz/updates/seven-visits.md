# How often must a cycle visit 7 modulo 8?

**Computation-dependent paper argument (PR #180).** No Lean. The external
inputs and the finite counts below were **not** reproduced here. The two
final cutoffs and the constants 2449 and 68 were rechecked from the stated
bounds.

T is the shortcut map. A **mark** is a visit to 7 mod 8, which is the
same as the start of three consecutive odd inputs. On a nontrivial positive
cycle let K be the least period, q the odd count, m the minimum and d the
number of marks. Put Λ = K ln 2 − q ln 3.

## Statement

Assume the inputs below. Then

    0 < Λ < 1.44 × 10^(−26) + (2449/m + 10^(−33)) d.             (1)

* **No marks:** q ≥ v + s = 164993969007900904515659663.
* **q < 1643749725074** forces d > 751000. The half-height scan
  (below) strengthens this to **d > 27000000**.

The first cutoff is reported as over 94 times the odd-count bound in
rStation 186, Theorem 3 (manuscript). The new ingredients are three: an
observation time that varies separately at each height cutoff, a floor
imposed at every prefix, and separate charging of the low portions of
marked laps. This does not exclude cycles and does not force marks at
large periods.

## External inputs (open)

1. rStation 186, Theorem 1 (preprint computation), at F = 2^129. For
   every positive x < F, within 185 steps the orbit visits 1, makes a
   mark, or descends strictly below x. This does not imply convergence
   below F.
2. Barina (2025): m ≥ 2^71 on nontrivial cycles. This is used only in the
   marked case.

A mark-free cycle has m ≥ F by input 1 applied at its minimum. The same
holds for the least state of a mark-free divergent orbit.

## 1. Low portions

Cut the lap just after each mark. In each piece, remove the suffix from the
first state below F through the final mark, or remove only the mark if no
state is below F. The remaining states G are all ≥ F, and G has at most d
exits.

To charge a removed portion, run first-descent blocks of length ≤ 185
until a mark (a tie counts as a mark). Put a_i = ceil(i log₃ 2) and
P_j = Σ_{i<j} 2^i/3^(a_i). Every k ≤ 185 with 3^a < 2^k has
3^a/2^k ≤ 3^94/2^149 < 0.991. Since m ≥ 2^71, the correction factor is
(1+1/(3m))^185 < 1/(1−2^(−60)), so a nominal multiplier below one means an
actual descent. A descent block of length j ending at y satisfies

    1/y − 1/x ≥ [(1−2^(−60)) 2^j/3^(a_(j−1)) − 1]/x.

The largest ratio of P_j to this bracket occurs at j = 149 and lies in
(9679, 9680), and P_185 < 113. By telescoping, each removed portion costs
at most 9794/m in reciprocal sum.

## 2. Counting G by variable-time shells

Let C(B) = #{x ∈ G : x < B}. For F ≤ A < B and 1 ≤ k ≤ 168:

* at most kd sources leave G within k steps (injectivity);
* at most C(A) end below A;
* every other source has a 111-free parity word of length k.

The floor gives (1+1/(3F))^168 < 1 + 1/Z with Z = 2^110. So the actual
prefix multiplier is below (1+1/Z)3^a/2^j, and only words with
B(Z+1)3^a > FZ2^j at every prefix survive (2). Each word fixes one
residue mod 2^k, and its starts are ≥ L(a,k,A) =
max(F, 1+floor(AZ2^k/((Z+1)3^a))). This gives

    C(B) ≤ C(A) + kd + Σ_a n(B,k,a)·max(0, ceil((B − L)/2^k)),   (3)

with k chosen independently of the bit length of B. The grid
B_i = (16 + i mod 16)·2^(125+floor(i/16)) for 0 ≤ i ≤ 496 covers F to
2^160. A min-recurrence over j ∈ [i−16, i) and k within [bitlen−10,
bitlen+7], followed by summation by parts, gives the reported value

    (1/4) Σ_{x∈G, x<2^160} 1/x < 1.434 × 10^(−26) + 496·168 d/(4F).

The word counts n come from a transfer table on (odd count, trailing run
of ones). An independent terminal-decomposition recurrence is reported to
agree, giving 1.433936421928086 × 10^(−26). Reported values include
c_16 = 6845512879146 and c_496 = 213258740169419720.

**Tail (k ≥ 161).** Take A = 2^(k−1), B = 2^k and clock k. The negative
mate x − 2^k follows the same word and ends at T^k(x) − 3^a, so
3^a > 2^(k−1); this is the shell lemma of rStation 186, Lemma 8. Put
N_k = Σ_{3^a>2^(k−1)} [z^a](1+z+z²)^(k−a+1). Terms through k = 240 are
reported below 1.1 × 10^(−30). Beyond that, Σ 64^a over 111-free words is
≤ 14·18^k and a > 5(k−1)/8, which gives < 10^(−32). The exit error from
the grid and tail together is < 10^(−33) d.

## 3. From reciprocal sums to Λ

Let H be the reciprocal sum over a lap and O its odd part. The lap is a
permutation, so O ≤ 3H/4. Hence Λ = Σ_odd ln(1+1/(3x)) ≤ O/3 ≤ H/4.
Adding 9794d/(4m) gives (1). Two neighbours U = (u,v) > log₂3 > L = (l,s)
with us − lv = 1 finish the argument:

| u | v | l | s | Λ(U) ≥ |
|---:|---:|---:|---:|---:|
|256004315466458212152377694|161520739670482129581002297|5504938256213345873657899|3473229337418774934657366|1.4509e−26|
|1411629234715|890638885193|1193652440098|753110839881|7.796e−13|

If q < v + s then Λ ≥ Λ(U). Row 1 with d = 0 gives the mark-free cutoff.
Row 2 gives d > (7.796e−13 − 1.44e−26)·2^71/2450 > 751000.

## 4. Half-height scan

The reported exhaustive computation claims: for 2^71 ≤ x < 2^82, within
126 steps the orbit has a mark or a value ≤ x/2. It enumerates parity
cylinders to depth 82, pruning at three trailing ones or at nominal slope
≤ 1/2. It reports 172876808 leaves and a maximum of 126, with witness
x = 4263210880444433100147193. Two traversals are reported to agree.

With this claim, each removed portion costs < 270/M, where M = 2^71:

* first-descent blocks above D = 2^82 cost < 10/M;
* halving blocks below D cost ≤ 154/M, since Σ_{i≤125} 2^i/3^(b_i) < 154
  with b_i least such that 2·3^b > 2^i;
* the final mark block costs ≤ 106/M.

So Λ < 1.44e−26 + (68/M)d, and row 2 forces d > 27000000.

## Controls, scope and open questions

* **Escape.** A mark-free divergent orbit has full reciprocal sum
  < 5.76 × 10^(−26) by the same count with d = 0. There is no lap
  identity, so nothing is excluded.
* **Mirror and +5.** Three odd steps single out 1 mod 8 (mirror) and
  3 mod 8 (+5), and the mirror lap correction changes sign. The +5 cycle
  1 → 4 → 2 never visits 7. Neither input 1 nor the 2^71 floor transfers,
  so the controls are not tested.
* **Open.** Replay inputs 1 and 2, the grid counts and the scan. Can a
  longer parity horizon with exact residue restrictions improve the shell
  exponent itself, not just the constants?
* Related: [rotation-strip](rotation-strip.md) (finite cycle range).
