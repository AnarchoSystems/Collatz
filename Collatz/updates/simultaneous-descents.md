# Simultaneous forward drops for two multipliers (PR #203)

**Computer-assisted paper result.** No Lean. The C covers and the Python
mass calculation were **not reproduced here**. The output figures are as
reported.

T is the shortcut map. Units are positive integers prime to 3. R means
reaching 1.

## 1. Statement

Take (a,b) = (3,9) or (a,b) = (5,7). Let x be the least unit of a
component other than the component of 1. There is an odd unit v with

    x ≤ v ≤ 2^20 x,   T^d(v) = T^l(x)   (d ≤ 20, l ≤ 50),
    T^i(av) < x and T^j(bv) < x   for some 1 ≤ i, j ≤ 71.          (1)

Both arms run forward, and their clocks may differ. Taking x least
globally gives a failure of

    R(av) ∧ R(bv) ⇒ R(v).                                          (2)

As in [one-comparison](one-comparison.md), it suffices to test (2) on a
filtered list. Keep odd v whose minimum through 2⌈log₂ v⌉ steps exceeds
the larger of the two arm minima through 71 steps, and is ≥ v/2^20. This
list has O(M^0.947) members per interval of length M, by
[interval-compression](interval-compression.md) §1.

For (5,7), rStation 343 §§2–3 (manuscript) already gives the
unrestricted equivalence. The new content is the direct forward drops
and the count in §2.

Reported certificate: cells mod 2^n refined by units mod 2187 at n = 25.
The last nonempty level is 50 for (3,9) and 48 for (5,7). Every pruned
cell is checked on exact lines A + Bz.

## 2. Many failures for (5,7)

For each odd unit w > 100000 and each X ≥ 2^500 w, there are
Ω((X/w)^(1/63)) odd units q ≤ X such that q, 5q, 7q reach w, 5w, 7w at a
common clock. Hence, if Collatz fails, (2) fails for Ω(X^(1/63)) values
≤ X.

**Construction.** Take a block with k odd steps at positions
0 = s₀ < … < s_(k−1) within S steps, and carry
c = Σ 3^(k−1−i) 2^(s_i). Set q = (2^S w − c)/3^k, provided this is an
integral unit and c, 5c, 7c are all carries for the same (k, S). Parity
lifting realises the prescribed word, so T^S(mq) = mw for m = 1, 5, 7.

**Mass computation (reported).** Use k = 4, 5, 6 with positions ≤ 26 and
exclude prefix-extensions. This gives 14 shapes. With S up to 500 and
weight (3^k/2^S)^(1/63), the minimum child mass over units mod 2187 is
1030464 per million, which is ≥ 1. Since 2^S ≥ 4·3^k, each child exceeds
twice its parent. The prefix exclusion makes parents unique. The mass
y^(−1/63) is therefore superharmonic on the tree. Stopping branches at
X/2^500 gives ≥ (X/(2^500 w))^(1/63) leaves. The three arm labels are
inherited down the tree.

## 3. Scope

* No cycle or escape is excluded. The implication (2) is open.
* The mirror and +5 were not tested by the submission. The analogous
  controls of #202 suggest that they fail the comparison, but this is not
  verified.
* The count covers all odd units, not only the filtered list. Any bound
  o(X^(1/63)) on exceptions to (2) would prove Collatz.
* [permanent-words](permanent-words.md) (#204): conditional on
  manuscript pair laws, failures of the (3,9) implication over all odd
  units have order X/√log X per octave, as do all ten-arm words.
* [distinct-multipliers](distinct-multipliers.md) (#209): conditional on
  paper 355, failures of the (5,7) implication have density
  ρ²(1−ρ)/3 among integers, so o(X) failures on infinitely many octaves
  would suffice.
