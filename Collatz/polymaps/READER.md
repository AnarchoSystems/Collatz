# A quadratic reader for binary inputs

[BinaryReader.lean](../../optional/sieve/Sieve/BinaryReader.lean)
uses Std. Its namespace is `Collatz.Polymaps.BinaryReader`.
The motivation is a cost of the [two-counter encoding](Universal.lean).
Putting an n-bit integer A directly in an exponent requires Θ(A+1)
bits for the start. Instead we can load A during the orbit.

## Checked statements

Take P odd. For an odd positive x read bit floor(x/2) mod 2 and form

    U(x) = 1 + 2P floor(x/4),     G(x) = x U(x).

A register p contains k if x = p^k u with p not dividing u. For
each p > 1 dividing P, U(x) is 1 mod p. Thus multiplying any y by
U(x) preserves its register (`unit_mod`, `preserve`). The fuel prime
f **divides P**. If x has fuel k+1, G(x)/f has fuel k (`fuel`).
For other distinct prime registers division by f leaves the exponents
unchanged by coprimality. This last observation is on paper.

For y = x+4d, `difference` gives

    G(y) = G(x) + 2d (2U(x) + P y)

with odd final factor. For example, P = 15 and f = 3 send 3 and 63
to 1 and 9471. Their first reads agree and their next reads differ.

`split` concerns sequences X and Y at read times with X always odd.
Whenever reads agree through index i < k, suppose the two updates
from i to i+1 both apply G followed by multiplication by the same
odd rational a/b, with integral outputs. This is `Coupled`. If
Y₀ = X₀ + 2^(k+1) w for odd w, then the reads at 0 through k−1
agree and those at k differ. Cross multiplication allows even a very
long program of intervening register transfers. Agreement after
the first difference is unnecessary.

## A binary encoding on paper

Let P be a fixed squarefree product of odd register primes, including
fuel f and accumulator p. Let D be a product of powers of those primes
fixing the initial counters, with exactly n fuel units and zero
accumulator. Use seeds

    K(t) = D (1 + 2Pt),     0 ≤ t < 2^n.

All have the same registers. After reading b, divide G(K) by f,
then load A ← 2A+b by transferring A into an empty scratch register
at rate two, transferring back and adding b. The net multiplier
after G is p^(A+b)/f. On agreeing prefixes this rational is identical.
Thus two indices first differing at bit k from the low end have their
first different read at k. There are exactly 2^n words, so this is a
bijection. Leading zeros work because fuel fixes the length.

To encode a desired prefix, choose successive low bits of t. At
position k test the candidate with the new bit zero and flip it
if needed. Higher digits cannot affect that read. Evaluate the
first k+1 reads modulo powers of two starting at 2^(k+2). Each
application loses one bit by the difference identity, odd division
uses modular inverses, and modular powering needs only O(n)
multiplications per read because A has at most n bits. Hence the
encoder runs in polynomial time when D has polynomial bit length
and is supplied or efficiently computable. Loading can take
exponentially many actual transitions and the register can become
much larger than the seed.

As a finite check, modular simulation with P=105, f=3, p=5,
scratch prime 7 and D=3^n gave 2^n distinct words at every length
0 through 12. This is separate from the Lean statements.

## Limits

Multiplication by a common odd rational alone preserves the binary
valuation of differences. It cannot implement this loss of one digit.
Pure halving does expose bits but lacks this unit construction.
The ordinary, mirror and +5 affine odd branches already expose bits
through division by two. They lack the separate bank of conserved
prime registers used here. These observations exclude this particular
implementation only. They settle neither cycles nor escape for those
maps. Complexity and cycle-time questions are separate from `split`.
