# How few primes can cover a positive fraction of an orbit?

**Paper theorem (PR #154).** No Lean certificate. Write T for the shortcut map
and y_i = T^i(x). Suppose y_0,...,y_(t−1) are distinct. Let S be any
set of r ≥ 1 primes, possibly chosen after seeing the trajectory, and
call a positive integer covered when all its prime factors lie in S.
Count either

* odd inputs y_i that are covered, or
* indices i with 2y_i+1 covered (no parity restriction).

If the count is at least t/q for an integer q ≥ 1, then

    log t = O_q( r^(2/3) (log 2r)^(1/3) ),

uniformly in x and in the sizes of the primes. No abc or unit-equation
input is used. Distinctness enters only in the final count.

**Cycles.** A least lap has at least t/2 odd steps, because an odd step at most
doubles and an even step halves. Covering the lap therefore needs

    r ≫ (log t)^(3/2) / sqrt(log log t)

primes. This improves the Ω(log t/log log t) pigeonhole consequence in
[PeakSupport](../PeakSupport.md) and needs no high minimum.

**Escape.** On an injective orbit y_t ≤ x 2^(2s−t), where s counts odd
inputs. Hence s ≥ t/3 once t ≥ 3 log₂ x, and every long prefix has the
same support bound. Sets of size o((log t)^(3/2)/sqrt(log log t)) cover
only o(t) odd inputs, even when the sets vary with t. The shifted version
needs no estimate of s.

## Observations and corrections

Let z_i = y_i or z_i = 2y_i+1. If b is the parity of y_i then

    2 z_(i+1) = 3^b z_i + a,

where a = b for actual values and a = 1 for shifted values. Call i
eligible when a = 1. For i < j with i eligible,

    2^(j−i) z_j = 3^(b_i+...+b_(j−1)) z_i + C_ij,
    0 < C_ij ≤ 3^(j−i) − 2^(j−i),

where C starts at 0 and at distance h becomes 3^b C + 2^h a. So
gcd(z_i,z_j) divides a positive integer fixed by the intervening bits
(compare `Collatz.Moving.window_gcd` in [Exclusive](../Exclusive.lean)).

**Local assignment.** Cut into consecutive blocks of length m. In a
block, assign each prime of S occurring at selected (eligible, covered)
positions to one position of maximal exponent. Write z_i = A_i B_i, where
A_i holds the assigned prime powers. At most r labels occur per block, and

    B_i | R_i = ∏_{j eligible in block, j ≠ i} C_(min(i,j),max(i,j)),

because each unassigned prime power of z_i divides a z_j and hence the
correction. R_i depends only on the block word and the offset, and
R_i ≤ 3^(m²). This is the [assignment principle](prime-assignment.md)
applied locally.

## The finite bound

Put D = 8qr, assume t ≥ D, and take 1 ≤ d ≤ D and L = floor(D/d). Let U(X)
be the maximal divisor count up to X. Then

    t ≤ 2q d 2^d U(3^(d²)) (1 + 2rD²)^L.                       (1)

1. With m = D there are at most 2t/D blocks. At most 2tr/D = t/(4q)
   selected positions retain a prime. Every other one has
   z_i = B_i ≤ 3^(D²), so all exponents are below 2D².
2. Reassign with m = d. At most 2tr/(d(L+1)) ≤ t/(4q) positions retain
   more than L primes. At least t/(2q) selected positions pass both tests.
3. A survivor is determined by its d-bit word (padding the final block),
   its offset, the divisor B_i of R_i, and a sorted, padded list of at
   most L prime–exponent pairs. Each pair has at most 1+2rD² choices.
   Distinct inputs give distinct z_i, which proves (1).

Since log U(3^(d²)) = O(d²/log d), choosing d ≈ D^(1/3)(log D)^(2/3)
balances d²/log d against (D/d) log D. Both terms are
O(D^(2/3)(log D)^(1/3)).

## Comparison and limits

For a fixed short gap word, dividing by C_ij gives a two-variable unit
equation. The Beukers–Schlickewei bound on a group of rank ≤ 2(r+2)
yields only log t = O_q(r). The gain here comes from controlling all
corrections of one long word at once. The
[larger sieve](prime-sieve.md) (#155) improves the exponent to
(log t)²/log log t without external input, by counting collisions of
starts sharing a word. The [rank version](rank-sparsifier.md) extends
this to ranks and cosets, but depends on an external sparsification
theorem.

Controls: for actual values the mirror negates every correction and +5
multiplies them by 5. The proof survives with absolute corrections and
5^m 3^(m²) in place of 3^(m²). For shifted observations the positivity
step does not transfer verbatim to these maps. The submission reports
exact local row-divisibility checks for starts up to 256 on the ordinary,
mirror, +5 and +7 maps. Those checks are not reproduced here.

Neither cycles nor escape are excluded, because no upper bound confines
the values to so few primes. Open: can the divisor cost U(3^(d²)) be
reduced by requiring all row divisors to come from one common start
modulo their lcm?
