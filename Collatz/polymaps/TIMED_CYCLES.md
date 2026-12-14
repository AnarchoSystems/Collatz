# When a computation is a cycle

**Paper construction, folklore-level deduction.** Fix a finite deterministic
counter program with d ≥ 1 registers, increment and conditional decrement
with separate destinations for zero and nonzero, and one halt label.
The start has register 1 equal to n and the others zero. There is a fixed
total positive multiplicative residue map halving evens with this property.
If the program halts after t instructions with final register sum W,
the encoded start has **least period**

    2 (3n + 2t + W + d + 6).

Otherwise its orbit tends to infinity. The map has many odd branches.
The classical, mirror and +5 maps lack the independent divisibility
tests. No cycle or escape conclusion for any of the three follows.

## Compiler and timing

Use distinct odd primes for every label and register, including three
auxiliary registers B (backup), D (temporary), C (clock). Write u_q
for a tag prime and p_i for a register prime. A valid odd value is

    u_q ∏ p_i^(a_i).

Even inputs always halve, including zero. For odd inputs, require
exactly one tag prime to divide the input, with exponent exactly one.
If this fails, fix the input. Otherwise execute that label, choosing
a zero branch precisely when the relevant register prime is absent.
A transition to q' with simultaneous register changes δ_i multiplies by

    2 (u_q' / u_q) ∏ p_i^(δ_i).

Each negative change is −1 and is guarded by divisibility. All
decisions are determined modulo twice the product of squared tag
primes and all register primes. Each output is integral and positive
on positive inputs. This specifies the map even on malformed values.
On the encoded orbit the next state has exactly the new tag and new
register powers, multiplied by 2. Halving gives its odd code. Thus
each transition costs two iterates. There is no inert cofactor here.

Start at x_n = u_Start p_1^n. Use disjoint wrapper labels and the
following transitions. Each loop has one label with a guarded
self-loop and one outgoing zero transition.

| Label | Operation | Transitions on halt |
| --- | --- | ---: |
| Start | Jump to Copy | 1 |
| Copy | Move each unit of register 1 to both B and D, then exit | n+1 |
| Restore | Move D to register 1, then enter the program | n+1 |
| Program | Execute each ordinary transition and increment C simultaneously | t |
| Halt | Jump to the first clearing label | 1 |
| Clear 1 through Clear d | Drain every program register, including register 1 | W+d |
| Clear clock | Drain C | t+1 |
| Return | Move B to register 1, then jump to Start | n+1 |

D is already zero at program entry. The final jump has empty B,C,D
and restores the original vector exactly. No earlier positive odd
iterate has tag Start. The even value just before return **does**
have that tag but cannot equal the odd initial state. Summing the
table therefore gives the least period, including the case t=0.
In particular W ≤ n+t, so this period is Θ(n+t+1) for a fixed program.
The trajectory has zero transient. On a nonhalting computation C
increases without bound and every later value contains its prime
power. Even a machine looping through bounded work registers escapes.

## One fixed map and an uncomputable period bound

Choose one universal interpreter and never vary it again. Unary
register input suffices. Successive division by two by transferring
pairs to scratch and remembering the remainder in finite control
decodes bits. A leading 1 marks the end. Use two stacks for tape,
with a sentinel and fixed-width symbols. Push by repeated doubling
and adding bits, pop by the same paired transfers. Each simulated
transition takes at least one counter instruction. A fixed finite
program can therefore interpret every binary program on blank input.
Instruction-set conventions matter, as discussed by
[Dudenhefner](https://doi.org/10.4230/LIPIcs.FSCD.2022.16).
This construction allows a fixed finite number of registers.

Define BB(s) using **runtime** of halting binary programs of length
at most s for that interpreter's simulated universal machine.
Let H(B) be the largest least period of a periodic positive start
of at most B bits, or zero for an empty set. Prefix a program by 1
and take its binary value n. Then n < 2^(s+1), so for fixed constants

    bitlength(x_n) ≤ c 2^s + c',     H(c 2^s + c') ≥ 2 BB(s).

This is a logarithmic rescaling of the argument of BB. No computable
function bounds H. Indeed any such bound would decide halting by
testing return through the bound. More strongly, for an interpreter
with ordinary literal data, any computable function g of B can be
beaten eventually by a fixed program taking s as O(log s) literal bits
and running for more than max g(b) for b ≤ c 2^(s+1)+c'. Use the
interval between successive displayed input bounds. No exponential
lower bound on a decision algorithm is being inferred.

For this fixed map, pure periodicity, eventual periodicity and
boundedness are computably enumerable complete under computable
many-one reductions. Halting reduces to each, and a return or repeat
is a finite witness. Escape is co-c.e.-complete. Deciding existence
of *some* cycle of this one map is trivial since the default fixes
1. The input-dependent question is essential. The unary coding gives
no polynomial-time reduction from arbitrary binary programs.

## Where the one-prime certificate breaks

[OnePrime.cert_complete](OnePrime.lean) assumes a representation
x_t = p^(E t) W_t with W_t dividing W_(t+1), and eventual periodicity
of powers of p modulo the positive modulus. It gives a positive period
P and a multiplier l with x_(t+P) = l x_t preserving all P residue
classes under multiplication. For a multiplicative map the class
condition propagates the relation. On positive starts l=1 gives a
repeat, while l>1 gives geometric growth along every phase.

Here even steps divide by 2 and odd steps can remove distinct tag
and counter primes. Already the first tag switch removes an odd prime
and the following halving removes 2. No single p can absorb both
losses. With L program labels including Halt the table has L+d+5
tags and d+3 registers. It uses at most L+2d+9 denominator primes
including 2. This is a sufficient bound, with no minimality claim.
Universal certificate existence for all such maps would let a search
enumerate triples until it decided eventual periodicity on this
fixed map. Thus some escaping start has no such certificate at all.
Independently, even the returning starts cannot have computably
bounded first-return times in their bit length.

## Literature boundary

The simulation builds on Conway's prime-register technique described
in [Endrullis, Grabmayer and Hendriks](https://arxiv.org/abs/0903.4366).
[Kurtz and Simon](https://people.cs.uchicago.edu/~simon/RES/collatz.pdf)
study the uniform all-input question. [Michel](https://www.cs.cmu.edu/~cdm/projects/BusyBeaver/Michel1993-busy-beaver-Collatz.pdf)
analyzes particular record machines via congruence-defined iterations.
The timing table here is a direct wrapper around standard simulations.
It separates first return from halting at a sink and records the
input-size cost. No priority claim or Lean verification is intended.
