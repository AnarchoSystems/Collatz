# How few primes can cover a positive fraction of an orbit?

**Paper theorem, 15 December 2026.** Write T for the shortcut map and
y_i = T^i(x) for a positive integer x. Suppose the first t inputs are
distinct. Let S be any set of r ≥ 1 primes. Call a positive integer
covered when every prime dividing it belongs to S. Count either

* odd inputs y_i that are covered, or
* indices i where 2y_i+1 is covered, with no parity restriction.

If the count is at least t/q for an integer q ≥ 1, then

    log t = O_q( r^(2/3) (log(2r))^(1/3) ).

The constant is uniform in x and in the sizes of the primes. S may
be chosen after seeing the trajectory. The proof uses no abc or
unit-equation estimate. Distinctness matters only in the final count.

**Cycles.** In a least lap there are at least t/2 odd steps. Indeed
an odd step at most doubles and an even step halves. Taking S to cover
the lap gives, as t grows,

    r ≫ (log t)^(3/2) / sqrt(log log t).

This improves the log t / log log t consequence of parity pigeonholing
in [PeakSupport](../PeakSupport.md). It concerns the support of a whole
lap, without imposing a high minimum.

**Escape.** On a fixed injective orbit, 1 ≤ y_t ≤ x 2^(2s−t), where s
counts odd inputs. Thus s ≥ t/3 for t ≥ 3 log₂ x. The same lower bound
holds for the support of each sufficiently long prefix. More strongly,
any sets of size little-oh of the displayed bound cover only o(t) odd
inputs, even if the sets change with t. Both conclusions also hold for
the shifted sequence with no need to estimate s. To invert the estimate
one can first separate r ≥ (log t)^2, and otherwise use
log(2r) = O(log log t).

## The finite bound

Set D = 8qr. Suppose t ≥ D, choose 1 ≤ d ≤ D and put L = floor(D/d).
Write U(X) for the largest divisor count of any positive integer ≤ X.
Then

    t ≤ 2q d 2^d U(3^(d²)) (1 + 2rD²)^L.                     (1)

Let z_i denote the chosen observation. In either version

    2z_(i+1) = 3^b z_i + a,

where b is the parity bit of y_i, and a equals b for actual values
and 1 for shifted values. Call positions eligible when a = 1. For
i < j with i eligible, iteration gives

    2^(j−i) z_j = 3^(b_i+...+b_(j−1)) z_i + C_ij,
    0 < C_ij ≤ 3^(j−i) − 2^(j−i).

Indeed start the correction at zero and at distance h replace C by
3^b C + 2^h a. Thus gcd(z_i,z_j) divides a positive integer fixed by
the intervening bits. See [Moving](../Moving.lean) and
[Exclusive.window_gcd](../Exclusive.lean).

Partition into consecutive blocks of length m, allowing a shorter last
block. In each block select the eligible covered positions. Assign
each prime appearing there to one selected position attaining its
largest exponent, breaking ties by first occurrence. At a selected i
write z_i = A_i B_i, retaining in A_i the full powers of primes assigned
to i. The number of retained prime labels summed over the block is at
most r. Crucially,

    B_i divides R_i = product of C_min(i,j),max(i,j)
                      over all other eligible j in this block.

For each prime of B_i its entire power occurs at another selected
position, hence divides the corresponding correction. Distinct primes
multiply even if their witnessing positions coincide. Including the
uncovered eligible positions makes R_i a function of just the block word
and i's offset. In particular R_i ≤ 3^(m²). This uses the assignment
principle of [PrimeAssignment](prime-assignment.md) locally.

1. Use m = D. There are at most 2t/D blocks. At most 2tr/D = t/(4q)
   selected positions retain even one prime. All the others have
   z_i ≤ 3^(D²), however large the initial state.
2. Reassign from scratch with m = d. At most 2tr/(d(L+1)) ≤ t/(4q)
   selected positions retain more than L primes. Thus at least t/(2q)
   selected positions pass both tests. At each survivor every exponent
   is at most 2D² by the first test.
3. Encode a survivor by its d-bit word (zero-pad the final block),
   its offset, a divisor of R_i, and a list of at most L prime-exponent
   pairs for the second assignment. For the padded block include the
   extra eligible factors in the product so divisibility still holds.
   The list can be sorted and padded with blank entries. Each slot
   has at most 1 + 2rD² choices. The divisor is B_i, so these data
   reconstruct z_i. Distinct inputs give distinct observations.
   Counting codes proves (1).

For clarity, log U(3^(d²)) = O(d²/log d) for d ≥ 2. In the divisor
product the primes up to d contribute at most d log(1+2d²) to its
logarithm. The sum of exponents above d is at most d² log 3 / log d,
and e+1 ≤ 2^e. For large D choose d the ceiling of
D^(1/3) (log D)^(2/3). The two main costs d²/log d and (D/d) log D
are both O(D^(2/3) (log D)^(1/3)). The case t < D is immediate.

## Comparison and obstruction

For a fixed gap word between two covered positions, division by C_ij
gives a two-variable unit equation with fixed rational coefficients
after adjoining 2 and 3. At positive density, linearly many consecutive
selected pairs have gap ≤ 4q, hence one such word occurs ≫_q t times
for large t. Their first coordinates are distinct. The classical
[Beukers–Schlickewei bound](https://matwbn.icm.edu.pl/ksiazki/aa/aa78/aa7826.pdf)
on a group of rank at most 2(r+2) yields log t = O_q(r). The December
[unit-equation preprint](https://hexagonmath.org/pdf/2612.01634v1),
Theorem 1.1, conditional on its Theorem 2.1, would give log t = o_q(r)
by fixing each positive epsilon before sending r to infinity. That
form alone gives no particular power saving. Here the extra information
is the simultaneous collection of corrections on a long word. The
argument says nothing comparable for a general single unit equation.

For actual values the mirror negates all corrections and the +5 map
multiplies them by five. The proof survives using absolute corrections
and replacing 3^(m²) by 5^m 3^(m²) for +5, adjusting exponent limits.
For shifted observations the odd kick changes and the positivity proof
does not transfer verbatim. As a finite check, for starts 1 through
256 and 64 inputs partitioned at lengths 4, 8, 16 and 32, assigning
all eligible prime powers gave the following row divisibility checks.
These include repeated states and test the local step only.

| Map | Observations | Rows | Pair corrections |
|---|---|---:|---:|
| Ordinary | actual and shifted | 98548 | 571740 |
| Mirror | actual | 46892 | 244284 |
| +5 | actual | 34968 | 128745 |
| +7 | actual | 31892 | 102416 |

Neither a cycle nor an escape is excluded. No upper bound forces the
values into so small a prime set. Can the divisor cost be reduced by
requiring the row divisors to arise from one common start modulo their
least common multiple?
