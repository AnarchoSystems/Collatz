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

## Integrality criterion for a sparse gap-two word (PR #168, result 4)

**Paper lemma, checked here.** This is the first step of the PR's
asymptotic multi-break construction. The other steps (the choice
E = 1 + 3^b, the ternary linearization, the Fourier covering and the
excess bound) are separate scheduled results and are not recorded here.

An inverse gap g takes an odd z to (2^g z − 1)/3. In the coordinate
X = z + 1 the two updates are

    gap 1: X ↦ 2X/3,          gap 2: X ↦ (4X − 2)/3.

Let X_b be the coordinate after some prefix of inverse steps. For the
PR's endpoint y = (2^E − 1)/3 the prefix consists of b gaps one, so
X_b = 2^b (2^E + 2)/3^(b+1). Apply a+1 further positions, numbered
0,…,a, with gap two exactly at j_0 = 0 and at 1 ≤ j_1 < … < j_k ≤ a.
In the PR, j_i = a + 1 − r_i with R ≥ r_1 > … > r_k ≥ 1. Then

    X_final = 2^(a+k+2)/3^(a+1) · (X_b − (1+D)/2),
    D = Σ_{i=1}^k 3^(j_i) / 2^(j_i+i).                               (4)

*Proof.* Write each update as X ↦ c X − e, with c = 2/3, e = 0 for gap
one and c = 4/3, e = 2/3 for gap two. The total multiplier is
P = 2^(a+k+2)/3^(a+1). Dividing the correction of a gap two at j by P
gives (2/3) divided by the product of the multipliers at positions
≤ j. That product is 4/3 at j_0 and 2^(j_i+i+2)/3^(j_i+1) at j_i, so
the contributions are 1/2 and 3^(j_i)/2^(j_i+i+1).

**Criterion.** If X_b is an integer, the endpoint is an integer iff

    2 X_b ≡ 1 + D   (mod 3^(a+1)),                                    (5)

with powers of 2 inverted modulo 3^(a+1). The integrality of X_b for
the PR's endpoint is part of its linearization step and is not claimed
here.

**Final integrality suffices.** All intermediate values lie in ℤ[1/3].
If v₃(X) < 0, then v₃(2X/3) = v₃(X) − 1 and v₃(4X − 2) = v₃(X). So a
ternary denominator never cancels, and an integral endpoint forces
every intermediate state to be integral. If z is odd and
z' = (2^g z − 1)/3 is an integer, then 3z' + 1 = 2^g z is even, so z' is
odd and the forward shortcut path from z' reaches z in g steps. If
z ≥ 3, then z' ≥ 5/3, so z' ≥ 3. Starting from an odd y ≥ 3, the whole
word is therefore realized by odd predecessors ≥ 3. In the encoding
above this is the word w with the b prefix gaps first, followed by
positions 0,…,a. A solution q of the cleared identity (1) gives the
forward path through `realize`.

**Controls (checked here).** For the mirror, the inverse step is
(2^g z + 1)/3. With X = z − 1 the updates become 2X/3 and (4X + 2)/3, so
(5) reads 2X_b ≡ −(1+D). For +5, X = z + 5 gives 2X/3 and (4X − 10)/3,
and (5) reads 2X_b ≡ 5(1+D). The criterion therefore separates no map.
The +1 structure enters only through the endpoint 2^E − 1. The paths
reach 1, so there is no cycle or escape content.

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
