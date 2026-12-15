# Early ordinary joins after a separated climb

**Paper proof (PR #201).** No Lean. §§1–4 are self-contained, apart from
the tilt-and-mark method and first-return count of Weaver, rStation
paper 232 §5 (manuscript). The reasoning for those steps is reproduced
below. §5 is conditional on an external input. The submission's three
finite examples were checked here only for the pair relations
(A = 81t+2, B = 729t+20; B = 729A+1; B = 3A). The meetings and marks
were not reproduced. Several constants were checked here: the waiting
valuation, the contraction factor χ, the tilted drift and the exponent
3/160.

**Question.** Can a directed implication of the kind in
[one-band](one-band.md) (#194) be discharged by following both orbits
until they join? For a natural class of separated excursions, the
fraction that join early has a sharp transition at log C ≍ √log X.

## Setting

T is the shortcut map with odd step (3x+1)/2. Logs are binary and
λ = log 3. Fix integers g ≥ 0, h ≥ 1 and b, c, and put

    A = 3^g t + b,   B = 3^h A + c,   X ≤ t < 2X.

Examples are (81t+2, 729t+20), (t, 729t+1) and (t, 3t). The parameter t
may be restricted to any fixed nonempty set of classes modulo a fixed
odd integer.

Let M_i(y) = 3^(odd count in the first i steps)/2^i. For large C, let j be
the first date with M_j(B) ≥ C. This is a **separated climb** if

    M_i(B) ≥ 1 for 0 ≤ i ≤ j,   and   M_j(A) ≤ C^(1−η),

for a fixed small absolute η > 0. The condition depends only on a binary
prefix of t. At these clocks the affine errors are negligible.

## 1. Statement

There are ε, δ > 0 such that, for large X, C₀ ≤ C ≤ X^δ and
s = floor(ε log X):

1. Θ(X/C) parameters have a separated climb with j ≤ s.
2. Among them, the number with T^i(A) = T^k(B) for some 0 ≤ i, k ≤ s lies
   between

       c₁ (X/C) exp(−c₂ (log C)²/log X)  and  c₃ (X/C) exp(−c₄ (log C)²/log X).   (1)

3. The lower bound survives if we also require a simultaneous meeting
   and require the least ordinary joining height J to satisfy
   CB ≤ J ≤ K·CB. Here J is the least cap under which A and B are
   connected by reversible T-edges alone. In these examples the whole
   A-orbit misses every B-site through j, including the mark T^j(B).

If log C = O(√log X), a positive fraction join quickly. If log C grows
faster, the fraction tends to zero, even when different meeting dates
are allowed. For C = X^u with small fixed u, the loss is a factor
X^(−Θ(u²)). No leading constant in the exponent is claimed.

## 2. Fast fusion

In the fair 2-adic experiment, take the pair (z, 3^k z + e) with k ≥ 0 and
z Haar-uniform in ℤ₂. After each step, the unread digits parameterize
both arms as affine forms with odd strides. Order the arms by stride and
let U = |e|/3^k in the current coordinates. **Counted fusion** means
identical affine forms (k = 0 and e = 0). Counted fusion persists once
it occurs. For large n with k + log(2+U) ≤ κn and κ small,

    c·exp(−K k²/n) ≤ Pr(fusion by n) ≤ exp(−k²/(2n)).               (2)

The lower bound can also require that neither arm has a prefix
multiplier above an absolute constant through time n.

**Upper bound.** Each bit chooses the parity of the lower-stride arm.
The other parity then agrees or opposes, as determined by e. The signed
log₃ stride ratio is a martingale with increments bounded by 1, so the
maximal Azuma inequality gives the bound.

**Offset contraction.** U' ≤ (3^p/2)U + 1, where p is the parity of the
lower-stride arm. If every bit has conditional probability in
[0.45, 0.55], then E[√U' | past] ≤ χ√U + 1 with
χ = (0.45 + 0.55√3)/√2 ≈ 0.992 < 1. Each arm's square-root multiplier is
a nonnegative supermartingale.

**Waiting congruence.** At gap l > 0, the next j steps agree in parity
exactly when (3^l − 1)z + e ≡ 0 mod 2^j. Under fair bits, the expected
time up to and including the next opposition is therefore
≤ 2 + v₂(3^l − 1) ≤ 4 + v₂(l), since v₂(3^l−1) is 1 for odd l and
2 + v₂(l) for even l. Summed over levels up to m this is O(m).

**Small-gap return.** Claim: if k ≤ N^(1/4) and log(2+U) ≤ N^(1/4), then
the fair probability of fusion within N steps is bounded below. Proof:

* Burn floor(N^(1/3)) steps. The gap is then ≤ 2N^(1/3), and E√U stays
  bounded from then on.
* Run until the gap hits 0 or L = ceil(N^(9/20)). At oppositions the gap
  is a simple symmetric walk, so it exits at L with probability
  ≤ 2N^(1/3)/L. By the ruin Green function, each level gets ≤ 2a
  expected visits, so the expected duration is O(N^(1/3)L).
* So with probability 1 − O(N^(−1/10)), the gap hits 0 by N/2 with
  U ≤ N^6 (Markov plus a union bound over dates).
* Restart with budget N/2 and iterate down to a large fixed threshold.
  The failures sum geometrically to < 1/2. The final tie has a bounded
  integer offset d.
* An explicit word then fuses the arms in O(log(2+d)) bits:
  * for even d, take both arms even;
  * for d ≡ 1 mod 4, two steps give (3d+1)/4;
  * for d ≡ 3 mod 4, two steps give (3d−1)/4;
  * at d = 1, take the lower arm ≡ 4 mod 8.

**Lower bound in (2).** Burn floor(n/4) fair steps. With probability
≥ 0.95 the gap is then ≤ m = k + 10·ceil(√n). Until the gap hits 0 or 10m,
bias each opposition downward with probability (1+β)/2, where β = Dm/n ≤ 0.1.
Stop biasing after floor(n/4) further steps.

* The top exit has probability ≤ 1/10.
* Each level gets ≤ 1/β expected visits by the biased ruin formula, so
  the expected duration is O(m/β) = O(n/D).
* For large D, the gap reaches 0 by n/2 with positive probability, and
  then U ≤ n^6 except with probability O(n^(−2)).
* The small-gap claim finishes the fusion. A cap on the supermartingales
  keeps the multipliers bounded.

The controlled bits have relative entropy O(nβ²) = O(1 + k²/n) with
respect to fair bits (chain rule). If an event has controlled
probability p and fair probability q, then p·ln(1/q) ≤ 1 + O(nβ²).

## 3. Producing the separation

Tilt the low bits of t so that the B-arm is odd with independent
probability 3/4. The likelihood ratio at date i is then M_i(B).

Let G be the signed effective gap. It starts at h, and at each step it
adds B's odd bit and subtracts A's. Under the tilt, 3^(−G) and 1/M_i(B)
are martingales.

* Force two initial odd steps of B, at a fixed cost. After that, the
  probability that G ever hits 0 is ≤ 1/3, and the probability that
  the multiplier ever drops below 1 is ≤ 4/9.
* The tilted drift is 3λ/4 − 1 > 0, so the crossing happens by
  ceil(10 log C) with probability 1 − o(1). It cannot happen before
  r = floor(log C/(λ−1)).
* Up to level H = ceil(a log C), the gap walk at oppositions moves up
  with probability 3/4, so each level gets ≤ 2 expected visits. During
  an agreement, each bit past v₂(3^l−1) costs a factor ≤ 3/4, so the
  waiting bounds still sum to O(H).
* For small a, the walk hits a boundary within r − 2 steps with
  probability close to 1. After reaching H, it returns below H/2 with
  probability O(3^(−H/2)).

With tilted probability bounded below, G_j ≥ H/2 ≫ log C. Since
M_j(A) = 3^(h−G_j) M_j(B), this gives separation. Untilting at j gives
the lower bound ≫ 1/C on the probability of a separated climb. The fair
multiplier martingale gives the upper bound 1/C. This proves claim 1 of
§1.

## 4. Counting actual joins

Take ε ≈ 1/1000 and δ small. A fair experiment over s bits transfers to
integers t in the octave with count error O(2^s), and also within odd
residue classes.

**Upper bound in (1).** Counted fusion by time s must erase a gap
≫ log C, which costs exp(−c(log C)²/s) by the upper bound in (2).
Fusion before j is impossible, because fusion persists. A meeting at
dates ≤ s without equal slopes has at most one solution per cylinder and
date pair, so these cost O(s² 2^s) in total. Equal slopes force equal
dates by 2-adic valuation, and then the meeting is a counted fusion.

**Lower bound.** At j, both the gap and log(2+U) are O(m+1), so (2)
applies with n = s − j. Before the crossing, both multipliers are O(C).
The additive error over l steps is ≤ (3/2)^l, so every real value up to
the meeting is O(CB), while the mark is ≥ CB.

**Missing the mark.** Discard parameters for which A visits the mark.

* For dates before L = floor(3 log X/4), the unequal-slope count costs
  O(2^L) per cylinder.
* For later dates, put everything in I = [1, Y] with Y = O(CX). Use the
  first-return lists from rStation 232: from each z in T^L(I), list its
  first visit to I and the next L − 1 iterates. These lists cover every
  later visit to I.
* |T^L(I)| ≪ Y·2^(−L/40) + 2^L + (3/2)^L, by the binomial tail for words
  with > 0.6L ones and the affine formula for the rest.

Multiplying by O(2^m) cylinders and a factor L, the total is little-oh of
the lower bound in (1) for small δ, since the loss exponent at δ = 0 is
3/160 > 0. If A misses the mark, it misses every earlier B-site. In a
capped box an ordinary path forces a forward meeting, because the
truncated functional graph has one sink or cycle per weak component.
Hence J ≥ CB.

## 5. Fixed eventual labels (conditional)

Both starts can also be required to lie in a fixed eventual binary
label of positive natural density, such as reaching 1. Without the odd
modulus restriction (or with classes mod a fixed power of 3), this uses
the uniform lifting estimate C1355 (1) of rStation paper 355
(manuscript), which itself depends on C1332. This input is **open**.

Sketch of the argument. At date s, the common site of the full s-bit
cylinders runs through one residue modulo 3^b', with b' ≤ s + O(1), in an
interval of length V ≫ X/2^s. Take l = floor((log X)/4) further steps.
The input gives total-variation error
O_D(l² j^(−D) + exp(−cl) + 2^l 3^b'/V) with j = floor(l/4) and b' ≤ l/100.
The label is invariant along orbits, so on each cylinder it has its
natural density plus o(1).

## 6. Examples and limits

The submission reports the following examples at C = 8 (not reproduced
here). In each, the peak up to the meeting equals the mark, and A misses
it.

| A | B | j | mark | meeting date | common site |
|---:|---:|---:|---:|---:|---:|
| 228341 | 2055071 | 8 | 17556416 | 63 | 47 |
| 1646 | 1199935 | 6 | 13668020 | 81 | 20 |
| 6821 | 20463 | 8 | 174824 | 26 | 1460 |

* **Mirror and +5.** The waiting congruence and the gap argument hold
  for any odd translation. The bounded-offset fusion step differs. For
  +5, a difference coprime to 5 cannot vanish at equal effective count
  with identical initial slopes (reduce mod 5). For the mirror, negation
  conjugates the affine rules on ℤ₂, but the reach-one labels differ.
  There is no sign separation.
* **Cycles and escape.** Neither is excluded. A late or absent join is
  **not** a failed implication, so it cannot certify a failure of the
  arrows in [one-band](one-band.md).
* **Open.** (i) The rStation 355 input for §5. (ii) The constants in the
  exponent of (1). (iii) Whether joins at heights below CB can be forced
  in the regime log C ≫ √log X.
* **Compare.** Weaver, rStation 232 §5, counts tripling excursions and
  missed marks up to a factor exp(O(√log X)). The fusion estimate (2)
  extends this to gaps linear in the available time. Weaver, rStation
  124 Lemma 2, bounds the probability of nonfusion from above.
