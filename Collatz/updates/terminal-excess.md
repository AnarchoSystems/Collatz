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
  definitions of `step`, `run` and `run_add`.
