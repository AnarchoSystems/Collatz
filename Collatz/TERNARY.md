# Unequal competitor experiment

[Competitors.lean](Competitors.lean) checks that if x+5=2^t k with
k≥22, every z<x meeting the orbit at time t needs both more than t
steps and more odd steps than the original segment. For 3 | x it
needs at least two extra steps. The following stronger argument is in
progress. Keep x ≡ −5 mod 2^t, take t a multiple of three, and impose
3^D | x simultaneously. We aim to force more than D extra odds.

* Let a=2t/3 and y=T^t x, so y+5=3^a k. Suppose z<x reaches y with
  a+d odds where 1≤d≤D. Split just after d odds, at time j. The suffix
  uses a odds. By the mirror partner argument its length must be t+r
  with r≥0, and the intermediate state is 2^r(x+5)−u, where u reaches
  mirror 5 with a odds in t+r steps.
* Each pair of mirror odd steps from ancestors of 5 has product of
  factors (3−1/z) at least (14/5)(20/7)=8. Odd states are ≥5, and
  after 5 comes 7. Hence 5≤u≤5·2^r. Put v=5·2^r−u.
* The first j steps reach 2^r x+v. Since 3^d divides x, the same word
  is ternary-compatible with v. For v>0 it lifts to a positive start
  w reaching v in j steps, by Maximal.lift. For v=0 a word with any
  odd steps cannot lead to zero (prove the zero version of no_cross).
* Subtract identities to get z = w + 2^(r+j)(x/3^d). Thus z<x forces
  2^(r+j)<3^d, so v>2^r w. But v≤5(2^r−1) forces w<5. If r=1,
  w≤2 has orbit bounded by 2. If r≥2, w≤2 again fails, and w=3,4
  have orbits bounded by 8. This precludes the competitor.
* For any earlier t'≤t append the common forward tail to both paths,
  preserving the odd count difference. The two congruences on x are
  compatible for arbitrary finite t,D, but not simultaneously for all
  t,D on any one positive integer. No counterexample follows.
