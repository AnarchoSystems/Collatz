# Unequal competitor experiment

[Competitors.lean](Competitors.lean) checks that if x+5=2^t k with
k≥22, every z<x meeting the orbit at time t needs both more than t
steps and more odd steps than the original segment. For 3 | x it
needs at least two extra steps. [Ternary.lean](Ternary.lean) proves a stronger result. Keep x ≡ −5 mod 2^t, take t a multiple of three, and impose
3^D | x simultaneously. Every smaller competitor requires more than D
extra odd steps. The precise statement is `Maximal.arbitrary_budget`.
For every n,D the start can be chosen with

    22 · 2^(3n) · 3^D ≤ x+5 < 23 · 2^(3n) · 3^D.

For any i ≤ 3n, any z < x and **any** time s, if T^s z = T^i x then
odds(z,s) > odds(x,i) + D. In particular choosing z=T^i x and s=0
shows that no observed point is below x.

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
  w reaching v in j steps, by Maximal.lift. For v=0 the endpoint
  2^r x would be divisible by 3. This is impossible after an odd step.
* Subtract identities to get z = w + 2^(r+j)(x/3^d). Thus z<x forces
  2^(r+j)<3^d, so v>2^r w. But v≤5(2^r−1) forces w<5. If r=1,
  w≤2 has orbit bounded by 2. If r≥2, w≤2 again fails, and w=3,4
  have orbits bounded by 8. This precludes the competitor.
* For any earlier t'≤t append the common forward tail to both paths,
  preserving the odd count difference. The two congruences on x are
  compatible for arbitrary finite t,D, but not simultaneously for all
  t,D on any one positive integer. No counterexample follows.

## What happens above D?

[Excess.lean](Excess.lean) treats an extra allowance H. If a smaller
start meets the last endpoint using at most 2n+D+H odd steps, with D>0,
`seed_from_meeting` produces a positive ordinary Collatz seed w and time i
with

    2^H w < 5·3^H,    odds(w,i) = D,    2^i < 3^(D+H).

Cut off the last 2n odd steps as above. Write the remaining count as
D+h, with 0<h≤H. Peel only the last D odds of this remaining segment.
The state before those D odds is 2^(i+r)(x/3^D)+w. Each of the first h
odd steps multiplies the state plus one by 3/2, and even steps cannot
increase it. This gives 2^(i+r+h)<3^(D+h). The peeled word carries w
to v≤5·2^r, giving the seed bound.

* **Finite consequence.** `extra23` excludes every competitor with ≤D+23
  extra odd steps at every endpoint through time 3n when D≥12440.
  `halves16` checks that every integer from 2 through 65535 reaches
  at most half its value within 154 steps. Hence w reaches 1 by time
  16·154. The 1,2 tail violates the time bound above by `late_seed`.
* **Escape.** `Frequent H` asks for such meetings for unbounded D at
  fixed H. All other data may vary. By `escape_from_shortcuts` this
  would give a single escaping w in the displayed range, refuting
  Collatz. Indeed every bounded seed has a finite cutoff by `gain`
  and `bounded_seed`. Each odd step contributes a positive correction.
* **Cycles.** Even an unknown nontrivial ordinary cycle would have a
  finite cutoff. The escape implication cannot exclude such cycles.
  The mirror supplies the cycle through 5 in the construction. Changing
  the sign in the seed dynamics reverses the correction in `gain`.

The converse is open. An escape would still need to supply a complementary
mirror path. The endpoint v after i steps must be 5·2^r−u where u reaches
mirror 5 in 3n+r steps with exactly 2n odd steps. The small seed bounds
alone discard that constraint. Focus on the possible u before increasing
the numerical constants.
