# Least periods under forced halving

**Paper theorem.** Fix a map on the positive integers that halves
evens, fixes 1 and multiplies by a positive rational on each residue
class modulo m. Outputs must be integral on each whole class. Let H(b)
be the greatest least period among periodic starts of at most b bits,
or zero if there are none. Count odd primes across all reduced
multiplier denominators.

* At most one odd prime gives a computable constant bound on H.
* With two odd primes, one fixed map has H eventually greater than
  every total computable function of b. On its encoded returning
  runs the peak bit length is of the same order as the least period.

The bound concerns periodic starts. A long computation that ends at
a fixed point would instead give a long transient and period one.
These are informal deductions with no new Lean verification.

## One prime gives an explicit bound

Use the allowed odd prime p, choosing 3 if none occurs. Refine to
modulus M=2m. An odd class has odd reduced denominator since this
denominator divides every input there. Write its multiplier as

    2^s p^d u,    s ≥ 0,    d integral,    u positive and coprime to 2p.

One odd step and exactly s halvings take p^e w to p^(e+d) wu,
where p does not divide w. Put S=max s and D=max({0} ∪ {d}).
Compute E≥1 and P≥1 with p^(e+P) ≡ p^e modulo M for e≥E,
by iterating multiplication by p modulo M until a repeat. This
works also for p dividing M.

Every positive cycle visits an odd state. On its odd visits w stays
constant, since it can only acquire factors. Rotate to the minimum
exponent e₀ and use offsets h=e−e₀. The class at offset h is

    (w mod M) (p^e₀ mod M) (p^h mod M) mod M.

In particular for h≥E it depends only on h modulo P. Distinct odd
states of the cycle have distinct offsets.

If the peak offset reaches E, follow the last uninterrupted stretch
at or above E ending at the first peak. Its first offset is at most
E−1+D. Mark that offset and every subsequent strict running record.
Two marks cannot have the same phase modulo P. Otherwise the segment
from the lower mark to the higher one can be repeated after translating
all its offsets by their positive difference. All offsets stay at least
E, all class choices persist, and every intervening cofactor multiplier
is one. Iterating this translation gives unbounded offsets on a cycle.

There are therefore at most P marks. Each record raises the maximum
by at most D, so the peak is at most E−1+PD, also when it never
reaches E. Counting possible offsets and then original steps gives

    least period ≤ (1+S)(E+PD).

This argument bounds the return time without enumerating possible
initial cofactors or assuming invertibility modulo M.

### Bounded transients

On any bounded orbit, start after the initial halvings with exponent
e*. Record (e,w mod M) on odd visits. This determines all later
records since w updates by multiplication by u. Repeating a record
with a strictly larger w would repeat that multiplicative increase
forever. Thus on a bounded orbit the first duplicate record gives
a duplicate state.

Throughout a stretch with e≥E the same translation argument applies
to strict running records of e, now using the pair (e mod P,w mod M).
Equal pairs at two records allow the exponent to grow without bound.
There are at most PM records per stretch. Its first exponent is at
most max(e*,E−1+D). Hence all exponents are at most

    J = max(e*,E−1+D) + PMD.

Within M(J+1) accelerated transitions a record repeats. For a b-bit
start the transient plus least period is therefore at most
b+(1+S)M(J+1), linear in b since e*≤b. Initial halving alone realizes
linear transients on powers of two. This estimate also decides
boundedness by finite simulation using b in place of e*.

## A program that returns exactly on halt

Use the [timed cycle construction](TIMED_CYCLES.md) at the level
of a finite register program. We detail its interface since compiling
a step will change its cost. Fix a universal binary interpreter with
literal data. Encode a program by the integer n obtained by prefixing
a 1 to its bits. A fixed counter program can decode n by repeated
division by two with remainders in control, using scratch transfers.
It simulates a tape by two stacks stored in a fixed base, with push
and pop implemented by multiplication and division with remainder.
Use at least one instruction per simulated step. The instructions
are unit increments, conditional decrements and jumps.

At Start only the input register has n units. Use fresh labels and
three extra registers, backup, temporary and clock.

1. Copy the input by moving each unit into both backup and temporary.
   Restore the input from temporary, leaving backup untouched.
2. Run the program, incrementing the clock in every instruction.
3. On halt drain each work register including input, then the clock.
   Transfer backup to input and jump to Start.

No other transition enters Start. These simultaneous moves are
finite lists of guarded unit operations. At return all registers
except input are zero, with input exactly n. On nonhalting runs
completed instructions have unbounded clock.

## Two counters, including all intermediate states

Assign distinct primes p_i to the registers, using 2 for input,
a larger prime for backup, and the largest prime for clock. At
wrapper instruction boundaries use two counters

    A = ∏ p_i^(register i),     B = 0.

A unit increment multiplies A by its prime p by transferring each
unit to p units of B and moving B back. For conditional decrement,
transfer complete groups of p to B keeping the remainder in finite
control. If the remainder is zero restore the quotient from B.
Otherwise restore the original A from B and the remainder. These
are the positive and zero branches respectively. Every routine
terminates, restoring empty scratch. A jump takes a control move.
Use fresh internal states for each routine, with a unique external
Start and no entry to it until restoration is complete.

Here is the arithmetic encoding of [#97](https://github.com/AnarchoSystems/Collatz/pull/97),
included to make the period argument independent of that PR. Number
all machine states by positive integers q<L=2^k, k≥1. Use odd codes

    C(q,A,B) = 3^(q+LA) 5^(LB),    modulus M = 4L · 3^(2L) · 5^L.

Modulo 4L the order of 3 is L and 5^L is 1. Both squares minus one
have binary valuation 3, and each further squaring raises this by
exactly one since the previous square is 1 modulo 8. For k=1 check
3 modulo 8 directly. Thus the residue 3^q modulo 4L reads the state.
Test A and B for positivity by divisibility by 3^L and 5^L.

Halve evens. For an odd input with a recognized state use these
tests to select its transition. If it consumes i,j units and produces
u,v with next state t (all unit counts zero or one), use

    multiplier = 2 C(t,u,v) / C(q,i,j)

only when the denominator divides the input. This guard is constant
on classes since the denominator divides M. Fix all other inputs,
including 1 because q=0 is unused. On valid codes division removes
the old state and consumed units exactly. After multiplication and
one halving we get C(t,A−i+u,B−j+v). No further primes are required
in the denominator. The register primes p_i occur in the finite
control routines, independently of the factors of this multiplier.

## Return, escape and peak bit length

Start at x_n=C(Start,2^n,0). If the wrapper returns after T compiled
two-counter transitions, the least period is exactly 2T. An earlier
odd return would have to read Start, and even states cannot equal x_n.
There is zero transient. If the simulated program never halts, the
arithmetic trajectory is unbounded already at instruction boundaries
because of the clock. Any repeated state anywhere, even during a
scratch transfer, would force a periodic tail and boundedness. Thus
all states are distinct, which on positive integers implies escape
to infinity.

For a halting run let t be the number of program instructions
excluding the wrapper and V the maximum register product A at
wrapper instruction boundaries, counting each loop iteration.
We have T≥t. In fact

    T = Θ(V),    peak bit length = Θ(V).

Each wrapper instruction starting with product a takes O(a) compiled
transitions. It uses a bounded number of transfers with fixed group
sizes, during which both counters are O(a). Thus the peak bit length
is O(V) by the code formula, also for the intermediate doubled
states. The boundary attaining V gives the reverse bound. The run
visits A=2^n at Start and A at least 2^n times the backup prime
to the nth power after restoration. Thus V≥2·2^n for n≥1, and
unit increments force T≥V−2^n≥V/2.

For the upper bound sum the starting products of wrapper instructions.
During copying the ratio per iteration is the backup prime times
the temporary prime divided by 2, strictly above one. Restoration
has ratio 2 divided by the temporary prime, strictly below one.
Each program instruction increases the product by at least the
clock prime divided by the largest work prime, strictly above one.
Each successful clearing step divides by at least two. Returning
backup to input has ratio 2 divided by the backup prime. These are
a fixed number of geometric stretches with only a fixed number of
exit and control moves between them. Their total is O(V), proving
the estimates. In particular for fixed constants c,C>0,

    2^(c(n+t)) ≤ V ≤ 2^(C(n+t+1)).

The lower bound uses the backup and clock at program halt. The
upper bound uses the fixed register primes and O(n+t+1) units.
Peak integer magnitude is exponential in its bit length. This
timing analysis is specific to these transfers.

## Rescaling the runtime maximum

Let BB(s) be the largest runtime of a halting program of at most
s bits on the chosen interpreter (zero if empty). For such a program
n<2^(s+1). The start 3^(q_Start+L·2^n) has bit length at most

    F(s) = 2L (1+2^(2^(s+1))).

Thus H(F(s))≥2 BB(s). The extra exponential in F compared to the
many-register encoding pays for storing the product in a counter.
The reduction is computable and gives no polynomial input-size claim.

For any total computable g on natural numbers, a fixed routine with
literal s computes the maximum of g(j) for 0≤j≤F(s+1), then executes
more than that many steps and halts. Its description costs O(log(s+2))
bits including the literal, hence fits in s bits for every sufficiently
large s. For all F(s)≤b<F(s+1), monotonicity now gives

    H(b) ≥ H(F(s)) ≥ 2 BB(s) > g(b).

This proves eventual domination on all sufficiently large budgets.
It says nothing about typical starts or a time lower bound for
a decision procedure. The one-prime result forces both odd
denominator primes to occur in this construction.

## Scope and sources

For comparison the direct doubling loop in
[#56](https://github.com/AnarchoSystems/Collatz/pull/56) has
explicit elementary return times. The interpreter here can also
be used to reduce halting to return to the input, eventual periodicity
and boundedness, since a nonreturning encoded orbit escapes.
Existence of some cycle is trivial because 1 is fixed.

The classical shortcut, mirror and +5 rules all lose the prime 7
at input 7, with next odd states 11, 5 and 13 respectively. More
generally each loses every odd input prime coprime to its translation.
Thus the constant cofactor on cycles cannot be inferred by this
divisibility argument. Nor do these rules provide the independent
control and zero tests of the construction.

The register technique follows [Conway](https://gwern.net/doc/cs/computable/1972-conway.pdf)
and [FRACTRAN](https://gwern.net/doc/cs/computable/1987-conway.pdf).
[Kurtz and Simon](https://people.cs.uchicago.edu/~simon/RES/collatz.pdf)
study the uniform all-input problem. No priority claim is made for
the compilation.
