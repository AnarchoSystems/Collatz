# A single periodic point with PSPACE-complete convergence

**Paper theorem.** There is a fixed map G on positive integers,
halving evens and polynomial of degree at most two in the quotient
on each residue class, with the following properties.

* The only periodic point is 1. Pure return is the test x = 1.
* From every N-bit start the orbit reaches 1 or enters a permanent
  geometric escape regime in at most 2^O(N) steps. Through first
  entry the largest bit length is at most 2^O(N).
* Hitting 1, boundedness and divergence are each PSPACE-complete on
  binary inputs under polynomial-time many-one reductions. Each has
  a deterministic linear-space algorithm.
* Both outcomes have infinite families attaining 2^Θ(N) steps to
  terminal entry and 2^Θ(N) peak bit length through that entry.
  In particular the convergent family has exponential transient
  and doubly exponential peak **value**.

The [quadratic reader](FIXED_SPACE.md) permits a malformed input to
remain in a bounded simulation loop. The modification here removes
that third possibility. It also gives an explicit decreasing rank
without assuming a valid simulated configuration. All arguments below
are on paper. The construction uses the fixed decider, primitive
stack implementation and triangular input encoding of the linked note.

## 1. Table and clock

Keep the three phases in [the source program](FIXED_SPACE.md#2-program-and-encoding).
In particular A is the input accumulator, H the loading scratch,
R the reserve, and f and g the two fuel primes. Add a distinct odd
prime for a countdown C. Let P include this new prime as well as
all original primes including the spare reject prime z. Choose Q a
power of two large enough for the modified finite control, and set
M = 8QP. Odd integers have the unique form

    E(q,K) = 2Q(K−1)+2q+1,    0 ≤ q < Q,   K ≥ 1.

On the class Mj+r with r odd, K = 4Pj+h for 1 ≤ h ≤ 4P.
The label q and h are fixed by r. Register contents are exponents
in K. The unrelated prime-to-P cofactor is unrestricted.

* Halve evens. For K even, label zero, padding or accept, output 1.
  In particular the whole class r = 1 has q = 0 and h = 1, so
  G(1) = 1. No normal transition targets label zero.
* Every other odd step outputs 2E(q',K'), then an even step halves.
  Phase 1 reads exactly as before. If f divides K, the new value is
  (K/f)(1+2P floor(K/4)) and the bit is floor(K/2) mod 2. Transfer
  A into H at rate two, transfer H back at rate one and add the bit.
  If f is absent, skip directly to the second header.
* At that header decrement g fuel if available. Transfer R into H at
  rate two. Each return transfer now consumes one H and produces
  **both** one R and one C. Return to the header. If g fuel is absent
  at the header, enter the decider. C is separate from the work mass.
* For every nonterminal phase 3 primitive, including a test or jump,
  first require C positive and the original guards satisfied. If
  either check fails, enter reject leaving K unchanged. Otherwise
  execute the primitive and decrement C simultaneously. A failed
  zero test with a defined alternative uses that alternative as usual.
  No simulation label jumps back into loading.
* Valid reject stays at reject and replaces K by zK, regardless of C.

Each transfer loop has one label with a guarded self-transition and
a zero exit. Phase 1 has two copies to remember the bit. Each fuel
test and its successful consumption are one instruction. Each
non-read update multiplies by a fixed rational a/b, with the product
of the distinct consumed primes dividing both P and h. Producing two
units uses a squared numerator prime. The guards inspect divisibility
of h. The read factor is 1 modulo every register prime and is odd,
so the only register change at a read is consumption of one f.
The read formula is quadratic since floor(K/4) = Pj+floor(h/4).
This checks integrality, positivity and the degree bound on the
entire table, including arbitrary entries at internal labels.

## 2. A rank valid at every start

Work first at odd states, counting an instruction and its forced
halving together. Give rank 0 to 1 and valid reject, rank 1 to
every other direct reset (including accept), and rank C+2 to an
active phase 3 label. Reset conditions have priority throughout.

For a loading label let m be the sum of all register contents,
including fuels and C. Let W be the same sum with the current
transfer source counted three times instead of once, using ordinary
weights off the transfer loops. Put u = v_f(K)+v_g(K). Define

    rank = 3^(5u + offset) (W+2).

| Label | Offset | Triple weight |
|---|---:|---|
| Read header | 4 | none |
| A to H | 7 | A |
| H to A | 6 | H |
| Add bit | 5 | none |
| Reserve header | 3 | none |
| R to H | 5 | R |
| H to R and C | 4 | H |

A transfer self-step takes three weighted units and adds at most
two. Even during clock production W decreases. Every other
loading-to-loading edge lowers the exponent by at least one.
For example a successful read changes 5u+4 to 5(u−1)+7.
A successful reserve header changes 5u+3 to 5(u−1)+5.
The zero exits, bit addition and header switch decrease the offset.
Only the add-bit edge can increase m, and both endpoints of
that edge use ordinary weights. On every other such edge m' ≤ m,
hence

    W'+2 ≤ 3m+2 < 3(m+2) ≤ 3(W+2).

For the add-bit edge W'+2 ≤ W+3 < 3(W+2) as well.

Entry into simulation replaces a loading rank by at most m+2.
Inside the simulation each continuing instruction spends one clock
unit. Timeout and guard failure go directly to rank zero, and an
accept label has rank one before resetting. Thus rank strictly
decreases before reaching either terminal outcome. This proof
allows arbitrary contents at every label, including nonempty scratch
on entry to a return loop.

For x = 2^v y with y odd use 2·rank(y)+v. Every halving reduces v.
An ordinary odd instruction outputs twice the next odd state, so
the extra unit from doubling is smaller than the rank decrease
after scaling by two. A direct reset outside 1 decreases rank as
well. An N-bit start has v ≤ N and K ≤ y ≤ x, so m ≤ N and 3^u ≤ K < 2^N.
The initial rank is at most 2·3^7·2^(5N)(3N+2)+N, including
starts outside loading. This proves the claimed all-start time
bound to 1 or an odd valid reject state.

At reject the odd subsequence is exactly E(q,z^i K), with intermediate
values 2E(q,z^(i+1) K). Both subsequences tend to infinity. In fact
E(q,zK) > 2E(q,K) since z ≥ 3 and E(q,K) = 2QK−a for a positive
a. The label repeats, while the integer does not. Individual even
steps still halve. No other periodic point is possible.

## 3. Space and height

A read can at most double the current bit length plus a constant.
Every other step adds at most a constant to bit length. There are
at most N reads because f fuel is never replenished. Thus after
T steps through terminal entry the bit length is at most

    2^N (N + O(T+1)) = 2^O(N).

This is a height estimate, not the storage needed to decide the
outcome. For that, use the [low-bits argument](FIXED_SPACE.md#3-upper-bound-on-every-start).
Strip initial twos and handle direct resets. Keep the label, exact
register exponents and K modulo 2^(N+2). Each successful read loses
one bit of precision. The factor involving floor(K/4) is multiplied
by 2, so m bits of K give m−1 bits of the product. Odd denominators
are invertible at every retained precision. Each successful read
leaves all exponents except f unchanged, and the other instructions
have fixed exponent changes. Each exponent has O(N) bits by the
height bound. There are constantly many of them. One can stop as
soon as a direct reset or valid reject is recognized. The rank
guarantees termination, requiring no table of visited states.

## 4. Why valid computations never time out

Use the fixed deterministic polynomial-space decider for true
quantified Boolean formulas in the source construction. Include
the input in a polynomial tape bound L ≥ n+2 for length n. Choose
a fixed integer a so the number of machine configurations is at
most 2^(aL). Such an a exists by counting finite states, head
locations and tape contents on L cells. A halting deterministic
run cannot repeat a configuration.

A stack of at most L+1 symbols of fixed width c, with its sentinel,
has value below 2^(c(L+1)+1). Doubling and scratch need at most a
constant multiple of this quantity. Push and pop use a constant
number of loops, each consuming at most that many units up to a
constant factor. The unit transfers to and from reserve are included.
There are constantly many such operations per machine transition,
and O(n+1) more to initialize and reverse the input. Consequently
a fixed integer b can be chosen so both the maximum work demand
and the primitive instruction count per transition or initialization
operation are bounded by 2^(bL). No phase 3 operation drains the whole
reserve. It is only tested or changed by units, so this estimate
is independent of the reserve size. Increase b to absorb fixed factors
and the final answer step. Choose for example

    S = (a+b+4)L + 4.

This dominates the logarithm of both the work demand and the total
primitive count, including initialization. One may increase the
fixed constants using the finite program before fixing the encoder.

Initialize A = R = 1, f fuel n, g fuel S and every other register
zero. At the end of phase 1 the stack holds the sentinel followed
by the input bits. Phase 2 starts with empty H and C. Its i-th
round returns 2^i units for i = 1,…,S. Hence

    R = 2^S,       C = 2^(S+1)−2.

Reserve and time are both sufficient. Clock operations never change
the simulated work counters.

For completeness the polynomial-time encoding from
[the input lemma](FIXED_SPACE.md#encoding-lemma) still works with
the enlarged P. Take D the initial register product and try
K(t) = D(1+2Pt), 0 ≤ t < 2^n. For y = x+4u and
U(x) = 1+2P floor(x/4), the difference yU(y)−xU(x) equals
2u(2U(x)+Py), with odd parenthesis for odd inputs. During agreeing
reads the subsequent transfers give the same odd rational multiplier
for both candidates. Thus the first differing bit i of t changes
exactly the first differing read at i, indexing from zero. Choose
successive bits by testing zero extensions. Each trial only needs
N' = n+2 bits of initial precision. A doubling round on accumulator
value A followed by bit β amounts to a net factor p^(A+β) for its
prime p. Use modular powering with the O(n)-bit exponent, losing one
bit per read. No exponential transfer loop runs in the reduction.
The input E(q,K(t)) has O(n+S+1) bits. Its orbit reaches 1 precisely
on acceptance and otherwise escapes.

Thus hitting 1 is PSPACE-hard. It coincides with boundedness, and
divergence is its complement. Deterministic polynomial space is
closed under complement, giving all three completeness claims.

## 5. Exponential examples without a hardness inference

Fix one true and one false closed formula. For each, enter the
reserve header directly with the corresponding fixed sentinel stack,
R = 1, g fuel m, all other registers zero and cofactor one. As m
grows the binary length N is m log₂ g + O(1). For sufficiently large
m both computations have ample resources. The last doubling round
alone returns 2^m units, costing at least 2^m steps. The reserve
prime at that point has exponent 2^m, giving at least 2^m bits.
Together with the upper bounds this proves both matching exponential
orders on each family. For the escaping family the peak is measured
only through first reject, as the full orbit is unbounded. For the
convergent family the transient is the time to the fixed point.

The decision problem, the simulated decider runtime, the loading
time and the eventual period are therefore distinct. On these two
families the decider runs on fixed inputs even as the loading cost
grows. The construction uses many independently selected residue
classes, several odd prime tests and a quadratic read. The ordinary
shortcut, mirror and +5 each have one affine odd rule and lack those
resources. This example separates orbit properties for the constructed
map. It establishes no complexity lower bound for those three maps.
