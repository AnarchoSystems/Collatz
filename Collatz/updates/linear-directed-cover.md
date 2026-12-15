# Linear rank bound for directed failures (PR #195)

**Computer-assisted paper reduction.** No density or analytic inputs, and
no Lean. The submission supplies a C program for the finite cover. It was
**not run here**. The algebraic identities and the final numerical
inequality were checked here. The extra implications are **open**.

T(x) = x/2 for even x and (3x+1)/2 for odd x. R(x) means x reaches 1. A
unit is a positive integer prime to 3.

    L(v):  R(729v+1) ⇒ R(v)            (v a unit),
    F(s):  R(81s+2) ⇒ R(729s+20)       (s ≥ 1, the arrows of one-band.md).

## Statement

Let N be the least positive start that misses 1. Then L fails at some
unit v and F fails at some s with

    N ≤ v ≤ 2^102 N,     (N−20)/729 ≤ s ≤ 2^600 N.                    (1)

So each family alone is equivalent to Collatz, and the least failure has
rank linear in N. [one-band](one-band.md) gives a universal family of size
O(log² X) but no such comparison. rStation 348 (manuscript) gives a
polynomial comparison. rStation 345 gives power-smaller witnesses for
almost all parameters. None of these yields a descent of the least failed
rank.

## 1. Paid moves and simulation of L by F

Paths are read in the direction in which missing 1 propagates. T-edges
are free in both directions. The edge v → 729v+1 is charged to L(v). A
path from a bad vertex to a good one must pass through a failed charge.

**Moves H(a,j): x → 3^a x + j**, for a ≥ 6 with j = 1, and for a ≥ 7 with
j = 2. Double x r = 2a−11−j times, charge L(2^r x), then apply r shortcuts.
This uses T²(1+4u) = 1+3u and T(1+2u) = 2+3u (both checked here). The
endpoint is a unit.

**L via F.** Choose 16 ≤ k ≤ 501 with 2^k v ≡ 20 mod 729. Powers of 2
cycle through the units mod 729 with period 486. Put
s = (2^k v − 20)/729, B(s) = 729s+20 = 2^k v and A(s) = 81s+2. Then
A(s) = (2^k v − 2)/9 and T³(A(s)) = 1 + 2^(k−3) v. With w_i = 1 + 2^i v and
s = 2^(i−7) v, the arrows link w_(i+1) to w_i:

    T(A(s)) = T^8(w_i),   T^6(B(s)) = T^14(w_(i+1))  (i ≥ 13),
    T^5(B(s)) = T^13(w_(i+1))  (i = 12),

and T^12(w_12) = 1 + 729v. Each link costs one F. All parameters are
≤ 2^493 v.

## 2. Finite cover (reported)

For every unit x, one of two words has affine multiplier < 1:

* **(a)** ≤ 65 shortcuts interleaved with H moves, each a ≤ 23. The test
  is 3^b < 2^n, where b is the odd count plus Σa.
* **(b)** First an inverse segment: d ≤ 14 inverse letters, e ≤ 6 of them
  odd. This gives v = (2^d x − c)/3^e. Then one H(a,j) with a ≤ 20, then
  i shortcuts with 1 ≤ i−d ≤ 65.

In both cases b ≤ 41.

The binary search leaves 28 classes mod 2^65. Reported survivor counts:
(24, 61522), (42, 1405663), (54, 490), (62, 110), (65, 28). Each remaining
class is split into the 1458 unit classes mod 2187 and covered by (b).
The exact ternary condition is 3^e | 2^d t − c and 3^(e+1) ∤ 2^d t − c. The
lifted value is known mod 2^(65+d), so the parities stay valid across
the whole cylinder.

**Need for a second place.** The class −1 cannot be covered by words of
type (a). The affine intercept is nonnegative, so the multiplier cannot
drop below 1. The inverse segment supplies a negative intercept.

## 3. From multipliers to integers

Take x > 100000. Each forward operation inflates the linear prediction by
at most a factor 1 + 1/x, and there are fewer than 90 operations. Also

    max{3^b/2^n : n ≤ 65, b ≤ 41, 3^b < 2^n} = 3^41/2^65 < 0.99,

and 0.99·(1+10^(−5))^90 < 1 (checked here). So a smaller unit is reached.
Starts ≤ 100000 are covered by direct iteration (reported). Every L
argument is ≤ 2^100 x, and nonunits reach a unit ≤ 2x. Together with §1
this gives (1).

## Scope

* **Mirror and +5.** The paid identities fail: for +5, T²(1+4u) = 1+3u
  fails at u = 0; for the mirror it fails at u = 1. So there is no
  transfer and no separation.
* **Cycles and escape.** Neither is excluded. The theorem shows that a
  counterexample forces an early failed implication. It does not prove
  any implication.
* **Open.** L or F themselves, and a decrease of the rank of the least
  failure.
* **Strengthenings.** A single comparison with ordinary witnesses is in
  [one-comparison](one-comparison.md) (#202), and two-arm forward drops
  are in [simultaneous-descents](simultaneous-descents.md) (#203).
