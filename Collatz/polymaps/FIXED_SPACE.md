# Fixed-map orbit complexity with binary input

**Paper theorem, not Lean-checked.** There is one total map F on natural
numbers, halving evens, with a fixed modulus M and a polynomial of degree
at most two in j on each class Mj+r, for which the following languages
of ordinary positive binary integers X are PSPACE-complete under
polynomial-time many-one reductions.

* Some iterate of X equals 1.
* The orbit is eventually periodic, equivalently bounded.
* The orbit tends to infinity.

In fact the decision algorithms use O(N) space for an N-bit start.
Polynomial-time reductions can increase length polynomially. No claim
of hardness for *return to the start* is intended. The inputs witnessing
hardness on the bounded side have eventual period one.

The map is given by a compiler below. Fix once and for all a deterministic
polynomial-space decider for true quantified Boolean formulas, including
a rejection rule for bad syntax. For instance, recursively enumerate
the two assignments of each quantifier, combining by AND or OR, keeping
the formula, assignment and evaluation stack. This takes polynomial space.
Use a fixed binary encoding. The only external complexity input here is
[TQBF completeness](https://cseweb.ucsd.edu/classes/sp10/cse200/space2.pdf).
The decider, alphabet, space polynomial and all primes are fixed before
the input is chosen.

## 1. The residue table

Use d counters, one distinct odd prime per counter. Include the two fuel
primes f,g, accumulator prime p, reserve, scratch, simulation registers
and a spare reject prime z. Let P be their product. Use Q labels including
padding, with Q a power of two large enough for the finite program below.
Label 0 is reserved for reset. Set M = 8QP. For 0 ≤ r < M:

* If r is even, output 4QPj+r/2. In particular F(0)=0.
* Otherwise write r = 2Q(h−1)+2q+1 uniquely with 1 ≤ h ≤ 4P and
  0 ≤ q < Q. Put K = 4Pj+h. The original integer is
  E(q,K) = 2Q(K−1)+2q+1. If h is even, q is zero or unused, or q is
  accept, output 1. In particular (h,q)=(1,0) gives 1 and F(1)=1.
* All remaining classes output 4Q(K'−1)+4q'+2, twice E(q',K').
  A non-read instruction sets K' = (a/b)(4Pj+h). Here a,b are
  odd positive constants for the class, b divides P and h. A transfer
  subtracts one from a nonzero source and adds c to the destination by
  using its prime to power c as a and the source prime as b. Pure
  increments and decrements use denominator or numerator one. Tests
  branch on divisibility of h, using a=b=1 for no counter change.
  Reject stays at reject with a=z and b=1.
* At a read with f dividing h, set

      K' = ((4Pj+h)/f) (1 + 2P(Pj + floor(h/4))).

  Select the next label by bit floor(h/2) mod 2. A read with f not
  dividing h leaves K alone and enters the second phase.

These formulas specify the polynomial for every residue, including
guard failures. In particular f divides P. A valid K stays odd and
positive, and every ordinary instruction costs exactly two map steps.
The next label is never 0 on a normal instruction. A reset is a
constant step. Thus arbitrary labels and even invalid data are covered.

## 2. Program and encoding

Write K = C ∏ p_i^{a_i}, with C coprime to P. The exponents are
the counters. Non-read instructions preserve C. At a read put
U(K)=1+2P floor(K/4). This odd number is 1 modulo each register
prime. Hence only the fuel counter decreases, by one, and C becomes
C U(K). The bit comes from the **whole K**, including register factors.

The following loops specify labels and jumps. Use a distinct label
for each test or instruction, with a guarded transfer and jump on the
same label. The bit b is remembered by two copies of the loop.

1. Read until f fuel runs out. After each bit, transfer accumulator A
   to scratch H at rate two until A is zero. Transfer H back at rate
   one until H is zero. Add b to A and return to the read label.
2. While g fuel is positive, decrement it and do the same two transfer
   loops with reserve R in place of A, without adding a bit. Enter
   simulation when g fuel runs out.
3. Simulate the fixed decider. All changes here are unit transfers
   between work counters and reserve. A request to spend unavailable
   reserve rejects. There is no jump back into loading.

For precision about phase 3, encode a stack by an initial 1 followed
by fixed-width symbols in binary, with the top at the low end.
The input stack uses one-bit symbols, last input bit on top. Pop it
onto a work stack to reverse it. Use two work stacks for the tape on
the left and right of the head, keeping the scanned symbol in control.
An empty stack supplies blank. Test for the sentinel 1 by decrement,
zero test and restoration, rejecting on malformed zero. Push a bit
by doubling via empty scratch, then adding the bit. Pop by consuming
units in pairs, adding one unit to scratch per pair, retaining the
remainder in control, then transferring scratch back. Every decrement
returns one unit to R and every increment spends one. Split these
operations into labels so even entry halfway through conserves total
mass, and reject on an unavailable required unit. Finite control
implements the fixed tape transitions and the final answer. These
operations implement a fixed finite counter program.

For input word w of length n take A=1, R=1, fuel counts n and S,
all other registers zero, and start at the read label. Take
S a fixed polynomial in n large enough that 2^S dominates the total
work mass needed. Explicitly, for a bound L ≥ n+2 on scanned tape
cells including input, symbol width c ≥ 1 and d counters, one may
use S = c(L+3)+d+4. Each valid stack has at most L+1 symbols, and
doubling scratch uses at most twice its source. Use a polynomial
L from the chosen decider. Phase 1 builds the sentinel followed by
w and phase 2 supplies 2^S reserve units. Thus reserve failure never
occurs on a legitimate simulation.

### Encoding lemma

Let D be the product of register powers just specified. Use

    K(t) = D(1+2Pt),     0 ≤ t < 2^n.

The factor in parentheses is coprime to P. Two indices first differing
at low-order position i give initial K values differing by 2^(i+1)
times an odd integer. For y=x+4u,

    y U(y) − x U(x) = 2u (2U(x)+Py).

The parenthesized factor is odd. Hence each agreeing read drops the
binary valuation of the difference by one. Through an agreeing bit
the subsequent transfers are identical, since the exponents agree.
The combined multiplier after the quadratic product is p^(A+b)/f
with A measured before the bit. Odd rational multiplication preserves
the valuation. Thus reads agree up to i and differ at i. This proves
a bijection to n-bit words. It is a triangular recoding, not direct
extraction of bit i of C. The related Lean work is [#49](https://github.com/AnarchoSystems/Collatz/issues/49).
This argument is independent of its verification status.

Choose bits of t from low to high by testing a zero extension and
flipping if necessary. Later choices preserve earlier reads. Compute
each trial modulo 2^(n+2), dropping a bit per read. Odd denominators
are invertible. Modular powering of p^(A+b) takes O(n+1) modular
multiplications because A has at most n+1 bits. No transfer loop is
executed by the encoder. D and E(q,K(t)) have O(n+S+1) bits. Thus
w maps in polynomial time to a binary start reaching 1 exactly on
acceptance, escaping on rejection. This proves hardness for reachability
and boundedness. For escape use the complement of TQBF, also
PSPACE-complete by deterministic space closure under complement.

## 3. Upper bound on every start

The following argument needs neither syntactic validity of an input
formula nor correctness of any counter invariant at entry.

**Loading lemma.** Strip at most N initial halvings. A reset is
immediate. Otherwise K ≤ X and initial total register mass is at most
N, since each prime is at least two. Only the read label consumes f,
never replenished, so at most N successful reads remain. The same
holds for the second fuel g. In either phase there are three possible
positions besides the header.

* In the outward loop with source u and scratch v, the remaining
  work leaves scratch v+2u and source zero.
* In the return loop it leaves source u+v and scratch zero.
* At the final addition or jump no transfer remains.

Consequently even a partial round starting with total mass m finishes
with at most 2m+1, also bounding every intermediate mass. The header
can only decrease mass. Entry inside a phase costs at most one extra
partial round there. A safe bound is 2N+2 rounds and

    B = (N+2) 2^(2N+3)

units, by doubling m+1. A round uses at most B outward and B return
transfers, two exit tests, a header and one addition or jump. Including
phase exits, 10(2N+4)(B+1) instructions suffice. The state graph
prevents reentry. A start in phase 3 skips loading altogether.

**Low bits lemma.** Track K modulo 2^(N+2), reducing the precision
by one for each successful read. With m bits known, the term
2P floor(K/4) is known modulo 2^(m−1), enough for the next product.
All other multipliers have odd denominator and lose no precision.
Register divisibility tests use the exact counters, each stored in
O(N) bits. Thus no reconstruction of the growing cofactor is needed.
In particular its size is irrelevant to testing the reset label.

**Frozen cofactor lemma.** After loading and before rejection, mass
is conserved on every simulation step, including an entry at any
internal label. The cofactor never changes. There are at most
Q(B+1)^d possible pairs of label and counter vector. On this part
of one orbit, equal pairs give *equal integers*. If neither terminal
label is seen in that many transitions plus one, a repeat forces
boundedness and excludes a later first visit to 1. Intermediate
even integers cannot equal 1. Reject multiplies K by z on every
return, hence tends to infinity including intervening states.
Acceptance or invalid reset reaches 1. Malformed starts may also
remain in a bounded loop without reaching 1.

The loading bound and simulation cutoff both have O(N) bits.
A step counter, the projected data and fixed-width modular arithmetic
therefore suffice in deterministic linear space. This proves membership
for all three problems. Runtime of this algorithm, number of map steps,
bit length of an iterate and least period are different quantities.
For example loading a final bit after a long nonempty prefix with
sentinel already requires exponentially many unit transfers in the
prefix length. This lower bound comes from the program itself.
It is independent of hardness and is not an exponential lower bound
in the padded start length.

## 4. A compression obstruction and the remaining boundary

**Paper deduction.** For any fixed positive multiplicative residue map
x ↦ a_r x / b_r of modulus m, take the fixed prime set comprising
all factors of m and of the positive numerators and denominators.
Write x = C ∏ p_i^{e_i} as above. C never changes. The vector and
C mod m determine every branch and every vector update. Repetition
of the vector is equivalent to repetition of actual values within
that orbit. This also decides what information is relevant to pure
return, without asserting an algorithm to decide it.

Send x to a string consisting of the residue and unary exponents with
separators. The transform runs in polynomial time by repeated division
by fixed primes. At length l there are at most m(l+1)^d such strings.
The set of codes of yes instances is sparse even when undecidable.
For reachability of a fixed positive target add a flag for exact
cofactor equality with that target. For a variable positive target
use both vectors and compare the two cofactors for equality.
Consequently none of these fixed-map problems, including divergence,
can be NP-hard under polynomial many-one reductions unless P=NP,
by [Mahaney's theorem, in its sparse-hard form](https://arxiv.org/abs/1610.05825).
This applies to multiplicative maps even with many denominator primes.
It explains why computable universality alone cannot supply the
desired efficient reduction. Compare [FRACTRAN uniform halting](https://arxiv.org/abs/0903.4366)
and the [repository simulator](Universal.lean).

A polynomial-time algorithm for this particular decidable quadratic
map would give P=PSPACE. The construction uses several odd prime tests
and coefficients with odd denominators, even though all even inputs
halve. It gives no degree lower bound for general affine maps with
translations. In particular the ordinary, mirror and +5 maps have
a single odd affine rule and no such independent register tests.
Their orbit complexity remains a separate question.

**Proximity in density only.** Fix h ≥ 1 and embed each active odd
state x as 1+2^h x. Change the ordinary shortcut map only on that
odd class modulo 2^(h+1). For an original transition to 2y with
odd y, output 2(1+2^h y), then ordinary halving gives the next
encoded state. Send original resets directly to 1. The original
state 1 is itself a reset. All branches remain degree at most two
by residue refinement. The modified set has density at most
2^(−h−1). The encoded reduction survives, hence hardness survives.
The all-start upper bound does not transfer because outside starts
can follow the classical map. Small density of changes says nothing
about coefficient distance or a single odd rule.
