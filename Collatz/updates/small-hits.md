# How often must a small prime divide x or x+1?

15 December 2026. [SmallHits.lean](../SmallHits.lean) removes the
[repeated word](forced-overlap.md) premise by observing two consecutive
integers at each cut. The second integer is the state plus one, which
need not be the next orbit state.

Write H for the number of inputs y among the first t steps with
gcd(y(y+1),385)>1, counting each position once. Here 385 = 5·7·11.
Let o count odd inputs. The following are unconditional Std proofs.

* On any nontrivial positive cycle, t ≤ 32H over a lap (cycle).
* On any injective trajectory, 3t < 92H + 104 for every sufficiently
  large t (escape). The same holds for any prefix with 3^o > 2^t.
* Put P = ∏ y(y+1) and L = lcm of the same terms. Then
  gcd(P,385^t) ≥ 5^H and 385P ≥ 5^H L. Indeed extract removes a
  single factor in {5,7,11} per hit, leaving B with L dividing 385B.

## Certificate

On residues r modulo 385 allow both edges to s = (3^b r + b)/2
modulo 385, where b is zero or one. Initialize V to zero and iterate

    V_new(r) = max(V(r), max_b (V(s) + 2b − 1 − 8 hit(r))).

This describes discovery. The Lean kernel checks the resulting
decimal table for both parities at all residues using 770 cases.
Along actual trajectories the inequalities telescope to

    2o + V(T^t x) ≤ t + 8H + V(x),     0 ≤ V ≤ 9.

The coefficient eight is optimal for this potential inequality.
The checked segment from 280975822 returns to the same residue in
20 steps with 14 odd inputs and exactly one hit. Its endpoint is
1281641642, so the residue return does not imply a cycle.

Above 32, the inequality (3+1/32)^5 < 2^8 gives 5t ≤ 8o on a
nondecreasing endpoint comparison. Existing finite descent puts
every nontrivial lap above this threshold. On escape,
[multiplier_diverges](../Growth.lean) and 3^29 < 2^46 give 29t < 46o
eventually. The two stated constants follow separately.

## Controls and limitation

The ordinary 1,2 cycle has no hits. The +1 choice enters the odd
edge. This same table fails at x=1 for −1, at 23 for +5 and at 3
for +7. Reflection transports the residue argument to the mirror
with y(y−1). Direct iteration with the original y(y+1) gives 3 hits
in 3 steps through mirror 5, 5 in 11 through mirror 17, and 3 in 5
through +5 start 19. These cycles pass the frequency test.

The result forces a linear number of small factors with multiplicity.
It permits all of them to come from y+1, and a long odd run can carry
one such factor unchanged. The logarithmic loss guaranteed here
is only linear in time. The [moving forms](../MOVING.md) require
loss on the scale of the heights. No inequality identifies this
arithmetic count with the [local matrix losses](../ArithmeticIncidence.md).
Can the argument force factors on distinct odd runs after removing
the automatic transport of y+1?
