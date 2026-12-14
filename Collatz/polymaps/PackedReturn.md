# Pure returns with binary control bits

**Paper reduction.** For a fixed table and support set as below,
one fixed map on the nonnegative integers suffices to test the
existence of a guarded return. Its modulus is a power of two and
every step has the form (a n+b')/2 with a positive odd integer
and signed integer b'. The test takes the OR of m pure-return
answers fixed in advance from the input. With the cost criterion
below this is a disjunctive truth-table reduction of failure of
the register bound. For m=1 it is many-one.

## Source and explicit premise

Let M=2^v m with m odd. A residue modulo M chooses positive odd a
and signed odd b. Assume az+b>0 for **every** positive odd z
matching the low v bits of that class, even if the residue modulo
m differs. An odd jump from x selects the entry at x and removes
all twos from ax+b. Fix a finite prime set S. The only input is
a positive odd integer tag s in binary.

Failure means there is no C bounding the sum of log₂(2u_i) by
C(H+log₂(2x₀)) on every path of H≥1 odd jumps and every subset
of its source times with positive u_i=x_i−s and all payload
ratios supported on S. The constant may depend on the input tag.

**Hypothesis for the cost interpretation** ([#126](https://github.com/AnarchoSystems/Collatz/pull/126)).
Failure is equivalent to the following witness. Require 2 in S.
For some c modulo m the pair (s,c) returns to itself after at
least one of these jumps, with each selected multiplier having
all prime divisors in S.

* At (z,r), use z modulo 2^v and r modulo m to select the entry
  by the Chinese remainder theorem. The two coordinates are
  independent.
* With e=ν₂(az+b), update to ((az+b)/2^e,(ar+b)·2^(−e) mod m).

The extra positivity hypothesis keeps the first coordinate in the
positive integers, even for an independent second coordinate.
The reduction from this pair problem to pure return uses no cost
hypothesis. We do not import a proof from a pending contribution.

## One table, including its unused classes

Let K be the least power of two greater than m, U=2^max(1,v).
Use modulus K U. Write every input uniquely as

    n=K z+r,     z≥0,     0≤r<K.

The index n modulo K U determines r and z modulo U, so it
determines parity even when v=0. Use least representatives for
all control residues. For m=1 the unique active control is zero.
The following ordered rules specify the full table.

1. For r≥m or 2 outside S, send n to K floor(z/2)+m.
2. Otherwise, when z is even, use (a,b)=(1,0) without looking
   up any odd branch.
3. When z is odd, select (a,b) by the guard above. If a has a
   prime divisor outside S, use the same destination as in rule 1.

In every remaining case compute the unique 0≤r'<m satisfying
2r'≡ar+b modulo m. The entry uses

    b' = K b + 2r' − a r,       n' = (a n+b')/2.

Indeed 2n'=K(az+b)+2r', so the new high coordinate is
(az+b)/2. This is integral by parity. It is positive for odd z by
hypothesis and nonnegative for even z. The possibly negative b'
therefore causes no domain exception. Each reserved transition
also has the required form with a=1 and b'=2m−r−K(z mod 2).

The region r≥m is closed and reaches n=m, a fixed point. Inputs
z=0 with valid controls undergo only strip steps or a reserved
transition. They remain in the closed region z=0. In particular
all inputs n<K are isolated from the queried seeds, even though
an equality test z=0 is unavailable to a residue table. Neither
region can cause a false pure return. The Chinese remainder guard
is defined on every active odd class. If using a partial source
table, an undefined guard can use rule 1 as well.

## Return correspondence and clock

Start at n=K s+c, 0≤c<m. At a supported odd pair the table
takes the first division itself. Write az+b=2^e y with y odd.
After j steps, 1≤j≤e, the coordinates are

    (2^(e−j)y,  (ar+b)·2^(−j) mod m).

The first step was proved above. While j<e the first coordinate
is even, so the next step only divides by two and transports the
residue by the inverse of two. This proves the formula by
induction. In particular no odd guard is re-evaluated in the
middle of a jump. These e steps have combined multiplier a and
combined denominator 2^e.

Consequently for every N>0 the code returns at exactly step N
if and only if a sequence of supported pair jumps returns to
(s,c) with division counts summing to N, with 2 in S. In the
reverse reading of a coded path, a returning path cannot have
entered the reserved region, and a return to the odd high
coordinate cannot be internal to a strip. Uniqueness of the
canonical code forces both coordinates to match. Conversely
every supported pair jump is simulated by the formula. Thus the
first positive pair return gives the least coded period by summing
its division counts.

Query all m codes nonadaptively. Writing K=2^k, each seed has
exactly k more binary digits than s, because k low bits are
appended. For fixed source data this is a constant number of
linear-time seed transformations. Explicitly K≤2m and KU≤4M,
so the number of compiled classes is linear in M. The support
test can use repeated division by primes in S. For variable
explicit tables and prime lists the construction and output
queries take polynomial time in the input and tag length. This
says nothing about the time an orbit takes to return.

## Controls

Use S containing 2 and 3. For the ordinary, mirror and +5 rules
M=1, K=2 and c=0. The valid even codes are twice the corresponding
shortcut states. Here the control bits test the construction,
without distinguishing the translations.

| Odd numerator | Tag | Odd return or tail | Packed seed | Least packed period from seed |
|---|---:|---|---:|---|
| 3x+1 | 1 | 1 → 1 | 2 | 2 |
| 3x+1 | 5 | 5 → 1 → 1 | 10 | none |
| 3x−1 | 5 | 5 → 7 → 5 | 10 | 3 |
| 3x−1 | 17 | 17 → 25 → 37 → 55 → 41 → 61 → 91 → 17 | 34 | 11 |
| 3x+5 | 5 | 5 → 5 | 10 | 2 |

For example the ordinary seed 10 reaches 2, then cycles between
2 and 4. Eventual periodicity would incorrectly accept this
pure-return query. Replacing S by {2} sends these odd entries
into the reserved region even when the ordinary tag is 1.

For a nontrivial control take m=3, v=0, K=4 and S={2,3,5}.
Use 3x+1 on residue zero and 5x+15 elsewhere. From (1,0) the
first jump ends at (1,1), and the latter guard then keeps the
control nonzero and the tag at 5 after one jump. None of the
three codes for tag 1 returns. Changing only residue zero to x+3
makes code 4 follow 4 → 8 → 4, while the integer 1 still follows
the other branch and reaches 5. Packing the control as the
actual high coordinate modulo three would miss this witness.

The encoding preserves the stated return test. It gives no
classification of escape or general undecidability for binary
affine tables. In particular the cycle information for the
ordinary map enters through the input instance. The clock
conversion never uses a special property of +1.

## Formal scope

[PackedReturn.lean](PackedReturn.lean) checks finite arithmetic of
the encoding. The table construction and all-time correspondence
are paper arguments. Only the cost interpretation takes the
explicit guarded-return premise above.
