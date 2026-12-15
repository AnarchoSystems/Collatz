# Inverse words in gaps one and two

**Lean (PR #168), formal-pending.** Module
[TerminalPower.lean](../TerminalPower.lean), theorem
`Collatz.TerminalPower.realize`. It has not been compiled here. It uses
`run`, `step` and `run_add` from `Collatz.Core`, where an odd x steps to
(3x+1)/2 and an even x to x/2.

## Encoding

A word w = g_1 g_2 ... g_n of Booleans lists inverse gaps, with the
**terminal** step first. A gap one (false) is a single odd shortcut step
z ↦ (3z+1)/2. A gap two (true) is an odd step followed by one halving,
z ↦ (3z+1)/4. The definitions are

    clock [] = 0,   clock (g::w) = clock w + (1 or 2),
    offset [] = 0,  offset (g::w) = 2^(clock w) + 3·offset w,

so that clock is the total number of shortcut steps and

    offset w = Σ_{i=1}^{n} 3^(i−1) · 2^(clock(g_(i+1) ... g_n)).

## Statement

**realize.** If y is odd and

    2^(clock w) · y = offset w + 3^n · q,                         (1)

then q is odd and run q (clock w) = y.

Proof. Write w = g :: w'. Then (1) becomes
2^(clock w')·(2^g y) = 2^(clock w') + 3(offset w' + 3^(n−1) q).
Cancelling the power of two (lemma `cancel`, by induction on the
exponent with parity bookkeeping) gives z with 2^g y = 3z + 1 and
2^(clock w')·z = offset w' + 3^(n−1) q. Lemma `edge` shows z is odd and
reaches y in g shortcut steps. Induction on w' gives an odd q with
run q (clock w') = z, and `run_add` composes the two runs.

## First power of two on the realized path

**first_power (PR #168, result 2), formal-pending.** Assume y > 1,
3y + 1 = 2^E and the identity (1). Then q is odd, run q (clock w) = y,
and run q i is not a power of two for any i ≤ clock w.

Proof. From 3y + 1 = 2^E with y > 1 we get E ≥ 1, so y is odd, and
`realize` applies. The private lemma `preserve` shows that run maps a
power of two to a power of two: 2^(n+1) halves to 2^n, and 1 steps to 2.
If run q i = 2^k with i ≤ clock w, then `run_add` gives
y = run (2^k) (clock w − i) = 2^j. Here j = 0 contradicts y > 1, and
j ≥ 1 contradicts y odd.

**Matching the ordinary-map notion.** The paper counts powers on the
ordinary 3x+1 trajectory, including the unhalved odd outputs 3x+1.
In the shortcut map each such output is twice the next shortcut value,
so it is a power of two exactly when that value is. Even steps agree
in both maps. So the first power of two on the ordinary trajectory
from q is 3y + 1 = 2^E, which comes right after y. This last step is a
one-line paper remark, and the Lean statement covers only the states up
to and including y.

**Open obligations.** Build check, including the definitional unfolding
`run 1 (t+1) = run 2 t` used in `preserve`. The asymptotic excess
construction of PR #168 is a separate scheduled result and is not
recorded here.

## Scope

* This is the converse direction of the affine trace identity
  2^t y = 3^a x + C restricted to odd-step words with gaps 1 and 2.
  Compare the general return identity (`Family.realize`,
  `affine_trace`) in the cycle-family files. No novelty is asserted.
* **Cycles and escape.** The lemma realizes finite paths. It contains
  no cycle or escape content.
* **Controls.** For the mirror or +5, the constant 2^(clock w') in the
  offset is multiplied by −1 or 5, and the same argument applies to the
  translated identity. The lemma does not separate the maps.
* **Open obligation.** Build check against the current `Collatz.Core`
  definitions of `step`, `run` and `run_add`, for both `realize` and
  `first_power`.
* **Controls for first_power.** For the mirror, E would be even, so
  (2^E + 1)/3 is not an integer. For +5, (2^E − 5)/3 is not an integer.
  So the hypothesis 3y + 1 = 2^E is specific to the ordinary map, but
  the lemma separates nothing. Its paths reach 1.
