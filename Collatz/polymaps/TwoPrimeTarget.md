# Reaching 1 under forced halving

**Paper theorem.** On positive integers fix a modulus m and a positive
rational multiplier for each residue. Require integral outputs on the
whole class, T(2x)=x and T(1)=1. Count the distinct odd primes dividing
the reduced denominators across the table.

* With at most one, reaching 1 is decidable for every fixed table.
* With two, some single fixed table has c.e.-complete reachability
  of 1 under computable many-one reductions. Its only modulus primes
  are 2, 3 and 5. Every simulated instruction takes an odd step and
  a halving.

Only the positive start varies. The modulus may be large. This
distinction is essential even for multiplicative maps. If it is a
power of two, every reduced denominator divides that power, since
it divides two successive positive representatives and hence their
difference. On odd classes the denominator must then be one.

## One odd denominator prime

Pick the allowed odd prime p, choosing 3 if none is needed. Use
M=2m to distinguish parity. For an odd representative the reduced
denominator divides that representative, hence is odd. Write the
multiplier as 2^s a / p^j with a odd. The result on every odd x
in the class has valuation exactly s at 2. Thus after the step
and s forced halvings the next odd state is a x / p^j.

Define U on odd classes by that formula and on even classes by
a=1,j=0. Extend the coefficient functions by these defaults outside
[0,M). This gives exactly the input to
[OnePrime.decidable_mulMap_reach](OnePrime.lean). We have p≥2,
nonzero residues modulo p multiply to nonzero residues by primality,
M>0, all numerators are positive, and for every natural x,

    p^j(x mod M) divides a(x mod M) x.

Indeed on odd classes the original integrality gives this after
cancelling the coprime power of two. Even classes include zero.
Nothing divides a residue by a possibly nonunit numerator or by p.
Equivalently, writing x=p^e w, its residue is the product of the
residues of p^e and w even when p divides M.

First halve away any initial powers of two. Starting at the resulting
odd integer, the U-orbit lists exactly the odd visits, including
consecutive odd steps and the fixed point 1. No skipped value equals
1. The terminating search from the cited Lean theorem with target 1
therefore answers the question. This application to forced halving
is a paper deduction.

### A direct description of the basin of 1

In fact the successful starts are exactly 2^h p^e with h≥0 and e
in an effectively ultimately periodic set. To see this, every prime
outside {2,p} persists by divisibility. On a pure odd power p^e,
reject forever if a new prime occurs in the numerator. Otherwise
the exponent changes by a fixed integer depending on p^e modulo M.

Compute a threshold E≥1 and period P of p^e modulo M by iterating
multiplication by p until a residue repeats. Above or at E each
phase e mod P thus has a rejection edge or a constant displacement
to another phase. Follow the finite phase path ignoring the threshold.
It either rejects or enters a cycle. For sufficiently large e all
partial sums through the first traversal stay at or above E, with a
computable cutoff from the finitely many paths. Rejection fails to
reach 1, as does a cycle with nonnegative total displacement. For
a cycle of displacement −d<0, d is a multiple of P. Starting d higher
follows the same prefix and one extra full cycle to exactly the
lower start's cycle entry. Success is therefore periodic with period
d on this phase beyond the cutoff. Take the least common multiple
of P and all such d. The terminating decision above supplies the
finite initial table and one full period. This description counts
exponents and makes no regular-language claim for binary integers.

## A single machine and a single target

Use finite deterministic counter programs with increments and
conditional decrements with separate zero and positive destinations.
For the importance of the instruction set see
[Dudenhefner](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.FSCD.2022.16).
Here are the compilation details to fix the quantifiers.

Take one universal Turing machine on a computable binary encoding
of machine and input. A fixed finite register program simulates it
with two stacks and scratch. Hold the current symbol in control.
In base larger than the alphabet, encode a stack by its digits with
the top least significant, using positive digits for symbols and
zero for the empty stack. A push multiplies by the base and adds
a digit. A pop transfers complete groups of that base to scratch,
retaining the remainder in control, then moves the quotient back.
Popping the empty stack supplies a blank. A tape move pushes the
written symbol on one side and pops on the other. Multiplication
uses a transfer adding a fixed number per unit and a transfer back.
Initial register contents are computable from the finite input.

Compile these registers R_i to two counters A=∏ p_i^R_i and B=0
at instruction boundaries, with distinct auxiliary primes p_i.
An increment multiplies A by p_i by the same transfer. For a test
divide A into groups of p_i, accumulating the quotient in B and
keeping the remainder in control. For remainder zero transfer B
back to A and take the positive branch. Otherwise restore A by
multiplying the quotient back and adding the remainder, and take
the zero branch. Each routine terminates and restores empty scratch.
The p_i are constants in finite programs of unit moves. They never
occur as extra factors in a map multiplier.

On simulated halt drain both counters and enter a reserved state
q=0. All other states, including the initial and clearing states,
have distinct positive numbers. Only completion of clearing can
enter state zero. This fixes one two-counter program for every
instance. Neither the finite control nor its size depends on the
input. Write each transition as consuming i,j units from A,B and
producing u,v units respectively, with i,j,u,v in {0,1}. A tested
decrement consumes a unit only on its positive branch.

## Reading the state without a tag prime

Choose k≥1 with L=2^k larger than every state number. Set

    C(q,A,B) = 3^(q+LA) 5^(LB),      M = 4L · 3^(2L) · 5^L.

Modulo 4L, the order of 3 is exactly L and 5^L is 1. Indeed
3²−1 and 5²−1 both have binary valuation 3. Each subsequent
squaring increases that valuation by one since the previous square
is 1 modulo 8. For k=1, 3 differs from 1 modulo 8. For k>1 the
half-power of 3 differs from 1 modulo 4L by the same calculation.
This proves the order assertion since every proper divisor of L
divides L/2. Hence the code modulo 4L is 3^q, identifying q even
when A is arbitrarily large. On codes, A>0 iff 3^L divides x,
and B>0 iff 5^L divides x.

On evens halve. On odds find the unique active state q matching
3^q modulo 4L, fixing x if there is none. Apply the zero tests
above to select an instruction with destination t. Put

    D = C(q,i,j),     N = 2 C(t,u,v).

If D does not divide x, fix x. Otherwise use multiplier N/D.
This guard is a residue test since q+Li<2L and Lj≤L, so D divides
M. Thus even a malformed input sees a well-defined integral branch.
No active state matches 1. Malformed orbits may hit 1, but the
reduction uses only valid codes and the following invariant.

On codes the instruction guards imply A≥i and B≥j. Factoring out
D leaves exactly 3^(L(A−i)) 5^(L(B−j)). The output is therefore

    2 C(t,A−i+u,B−j+v).

The next step halves. Induction gives the complete simulated run
without any residual factor. The intermediate even values cannot
equal 1. An odd code equals 1 exactly when q=A=B=0, reached precisely
on simulated halt. The start C(q_start,∏ p_i^R_i,0) is computable
from the machine and input. This proves hardness, and iteration
enumerates positive instances. Both odd primes must occur in reduced
denominators by the first half of the theorem.

The two-step count is per compiled transition. The size of the
input code in bits is of order 1+L∏ p_i^R_i for fixed control.
No polynomial-time reduction, least-period formula or lower bound
on transient length follows from this argument.

## Formal scope

**Checked Lean statements.** [TwoPrimeTarget.lean](TwoPrimeTarget.lean)
proves positivity and oddness of the code, divisibility of a valid
input by D, the multiplication and division identity, and the exact
result after halving. `dvd_of_same_residue` transports the guard when
D divides the modulus. `code_mod_state` assumes the two power
congruences. `state_eq_of_same_residue` additionally assumes
injectivity on the state range and divisibility of the branch modulus
by the state modulus. These hypotheses are proved above on paper.

The fixed program, residue table assembly, basin description and
computability reductions are paper arguments. In particular the
checked step assumes a valid choice of consumed units. It does not
formalize the interpreter.

## Why the transfer to affine maps fails

Even with denominator 2, the odd input 7 goes to 11, 10 and 13
under the ordinary, mirror and +5 shortcut rules respectively.
The next odd values are 11, 5 and 13. Each loses the factor 7.
More generally any odd prime not dividing the translation is lost
when it divides the input, so choosing one exceptional prime cannot
repair the invariant. The obstruction is the additive term. Forced
halving and restricted denominators alone give no transfer of this
decision procedure to those three maps.

This result concerns a fixed target. The [timed construction](TIMED_CYCLES.md)
instead returns to the input using separate tag primes. The period
and escape questions for the smaller denominator budget remain
separate. See the [literature comparison](../../obstructions/LITERATURE.md#forced-halving-and-denominator-support-2026-12-14).
