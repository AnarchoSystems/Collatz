# Does refining the modulus reduce the residual work?

15 December 2026. `Core.sieve_10` leaves 64 of the 1024 classes modulo `2^10`,
and `Core.density` says the surviving **fraction** is at most `(55/56)^k`.
Since `2·(55/56) > 1`, that bound is compatible with a surviving **count**
that grows, and this entry shows that it does grow, at least like `2^(k/3)`.
A sieve of this shape therefore cannot be finished by taking `k` larger: every
three extra binary digits at least double the list of classes to handle.

[SieveGrowth.lean](../SieveGrowth.lean) uses Std and `Collatz.Core` only.

## Realizing a word

The missing half of the Terras–Everett bijection is a residue for a given
word. `Factors.distinct` already gives injectivity. `SieveGrowth.realize`
supplies the other direction, by an explicit recursion:

    realize w 0 = 0
    realize w (k+1) = if (run (realize w k) k) % 2 = w k then realize w k
                      else realize w k + 2^k

`affine_le` (the intermediate-time form of `Core.affine`) gives the two facts
that make the recursion correct: `parity_lift`, adding `2^k·j` does not change
any parity before time `k`, and `parity_flip`, adding `2^k` flips the parity at
time `k` exactly because `3^(odds r k)` is odd. Then `realize_lt` and
`realize_word` prove `realize w k < 2^k` and that its first `k` parities are
`w`. `odds_sumPar` and `odds_ones` convert odd counts into one-counts of the
word.

## Heavy classes survive

Call a class *heavy* if `2^t < 3^(odds r t)` for every `1 ≤ t ≤ k`, that is,
its coefficient `3^a/2^t` never drops below one. `heavy_not_good` shows a
heavy class is not `Core.Good k`, so it survives the sieve: the test needs a
time where the coefficient has dropped.

`mword i` is the word that is `1` at positions `≢ 2 (mod 3)` and carries the
`q`-th binary digit of `i` at position `3q+2`. Each block of three letters
contains at least two ones, and `mword_count` proves the invariant

    2·t + (t mod 3) ≤ 3 · (number of ones in the first t letters),

from which `heavy_pow` (`2·t ≤ 3·a` and `t ≥ 1` imply `2^t < 3^a`, by
comparing cubes) gives heaviness at every positive time. `bit_differ` and
`mword_differ` show distinct parameters give distinct words, and
`realize_inj` turns that into distinct residues. The conclusion is
`many_survivors`: for `3·j ≤ k` there are at least `2^j` classes modulo `2^k`
that `goodB k` cannot discharge.

## The exact counts

Recomputed in C by direct enumeration of `Core.goodB`, with exact big-integer
comparisons for `3^a` against `2^t`:

| k | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| survivors | 8 | 19 | 64 | 226 | 734 | 2114 | 7495 | 27328 | 93222 | 286581 |
| fraction | 0.125 | 0.074 | 0.063 | 0.055 | 0.045 | 0.032 | 0.029 | 0.026 | 0.022 | 0.017 |

The value at `k = 10` agrees with `Core.survivors_10_length`. The count grows
by a factor near 1.7 per digit at `k = 24`, so the bound `2^(k/3)` proved here
is far from sharp; no attempt is made to determine the growth rate. The
fraction keeps falling, as `Core.density` requires. Both facts are compatible,
and together they are the precise sense in which the sieve improves and gets
worse at the same time.

**An observation, not a theorem.** For every `k ≤ 24` the survivors are
*exactly* the heavy classes: in that range `goodB k r` fails if and only if
the coefficient `3^(odds r t)/2^t` stays at or above one for all `t ≤ k`. Only
one direction is proved above. The converse — a class whose coefficient drops
is discharged — is the comparison `run r t ≤ r` at the least representative,
and in general that is the coefficient-stopping-time question of Terras 1976
(does the first drop of the coefficient coincide with the first drop of the
orbit?), which is open. So the equality in the table should be read as
computational evidence of the usual coefficient-stopping-time phenomenon in a
verified range, not as a characterization. If it did hold for all `k`, the
survivor count would equal the number of heavy words, which is a
transfer-matrix count with no dynamics in it at all.

## Consequences for screening

* A residue sieve at horizon `k` cannot terminate, and the residual list is
  not bounded: it grows at least exponentially in `k`. Any plan of the form
  "push the sieve to `k = 40` and check the rest" needs an argument for the
  surviving classes that does not itself depend on `k`.
* The survivors have a uniform description — heaviness is a condition on the
  parity word alone, with no reference to the sign of the `+1`. `Mirror.lean`
  has the same words with the same counts, so the survivors of the mirror
  sieve are the same residues. A method that works only on the survivors is
  therefore still sign blind unless it uses something beyond the class.
* The construction gives explicit hard classes at every scale: `realize
  (mword i) k` for `i < 2^(k/3)`. These are the natural adversaries for any
  proposed finite certificate.

## Question

Is the number of heavy words of length `k` asymptotically `2^(h·k)` with
`h = H(log 2 / log 3) ≈ 0.95`, the binary entropy at the critical odd
fraction, with the all-prefixes constraint costing only a polynomial factor?
The counts above give `log₂(count)/k ≈ 0.76` at `k = 24` and are still rising.
Settling this would give the exact asymptotic workload of the sieve, and it is
pure word combinatorics — a ballot-type problem with slope `log 2/log 3` —
with no Collatz content.
