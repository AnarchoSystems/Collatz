# Two odd prime powers and parity alone

**Paper theorem.** Let p,q be distinct odd primes, a,b positive
integers and M=2p^a q^b. On positive integers halve evens. On each
odd residue class modulo M multiply by a fixed positive rational,
requiring integral outputs on the entire class. Numerators are
unrestricted. The result includes maps fixing 1.

For every start of bit length B there are integers t₀≥0, P≥1, c≥1
such that for all t≥t₀,

    x_(t+P) = c x_t.

The period P of this relation is uniformly bounded for the table,
and t₀ is O(B). We give explicit constants. The starting counter
sizes and the number of primes appearing in a numerator are unrestricted.

## Odd visits

Every reduced denominator divides both a representative and that
representative plus M, hence divides M. On odd classes it is odd.
Write each odd multiplier uniquely as

    2^s p^u q^v r

with s≥0, signed integers u,v and positive integral r coprime to 2pq.
For an odd input p^i q^j w with w coprime to 2pq the next odd visit
takes 1+s steps. The accelerated update is

    (i,j,w) ↦ (i+u,j+v,rw).

Integrality ensures nonnegative exponents. Thus (i,j,w mod M)
determines the branch, elapsed time and next such triple. No division
modulo a nonunit is required.

For i≥a and j≥b the odd input has residue M/2. Indeed the quotient
by M/2 is odd. Throughout this interior the displacement (u,v)
and all other branch data are constant. If u,v≥0, entry starts
a geometric tail immediately, with multiplier p^u q^v r and
period 1+s. Each even phase scales by the same factor.

Let D≥1 be the maximum of 1 and all absolute coordinates of the
displacements, and S the largest s. Both are bounded by the maximum
bit length of a reduced numerator or denominator. Set

    T = M+D,     Q = (T+1) M²,     R = (T+1)² M.

In particular T≥max(a,b)+D. The powers of either prime modulo M
are periodic from exponent M on, with period at most M. Among
the first M+1 powers two coincide and multiplication propagates
the equality. The periods for the two primes may differ.

## A bounded number of regions per excursion

Use the corner i,j≤T. Its complement consists of

    A: i≤T, j>T       C: i>T, j>T       B′: i>T, j≤T.

Before the next corner visit or a geometric tail, at most three
consecutive stretches in these regions are needed. A stretch
includes all adjacent visits to the same region.

* If u,v≥0 in the interior, stop at the first interior visit.
  Outside the interior in A one has i<a and hence i'≤T.
  The corresponding assertion holds in B′. There is no direct
  switch of strips before stopping or reaching the corner.
* If u,v≤0 in the interior, A cannot leave except to the corner.
  In fact i<a gives i'≤T by the margin D, and otherwise i'≤i.
  The same applies to B′. C can only persist or feed a strip or
  the corner. The case of two zero coordinates already stops.
* Otherwise exchange axes if needed to have u<0<v. In A the same
  argument keeps i≤T. In C the second coordinate increases, so
  only A can follow C. From B′ one can go to the corner, C or A.
  Thus the order outside the corner is B′, C, A with omissions
  allowed.

This includes zero displacements, overshoots, and repeated returns
to the interior within a strip. The latter do not start fresh
stretches. In any nonterminal C at least one coordinate decreases
by at least one each step.

## A strip either pumps or exits

In A use the finite data

    (i, j mod L, w mod M),

where L≤M is the period for q above. While j>T these data determine
the branch, the next data and the change in j. At most Q data values
occur. If a stopping interior visit is possible, that condition too
is read from the data. In B′ exchange the roles.

If Q+1 consecutive visits are available within the stretch, select
the first repeated data. The intervening segment has length at most
Q. Let Δ be the change in the high coordinate j. If Δ≥0 the segment
repeats forever. At each replay the small coordinate is identical,
the high coordinate is translated by Δ, a multiple of L, and the
cofactor has the same residue at corresponding positions. All high
coordinates remain above T. Induction therefore gives the same
branches throughout. The integer ratio from one copy to the next is

    c = q^Δ ∏ r,

where the product runs over the segment. This includes Δ=0, even
when a numerator changes the cofactor.

For Δ<0 the same replay is valid only until the first exit.
Each complete replay lowers j by at least one. At the earlier
occurrence of the data, j is at most z+DQ if both coordinates were
at most z upon entry. A final incomplete replay costs at most Q
steps. Consequently the following bound covers any stretch up to
exit or discovery of a tail, counting accelerated steps:

    F(z) = Q(z+DQ+3).

It also covers C by the decreasing coordinate, and early exits,
including an exit on the first step. Both coordinates at exit are
at most G(z)=z+D F(z). Hence a whole excursion from outside the
corner takes at most

    A(z) = F(z)+F(G(z))+F(G(G(z)))

steps up to a corner or a tail. This is affine in z.

## Global constants and original time

After initial halving both exponents are at most B. The first
corner or tail therefore takes at most A(B) accelerated steps.
From a corner the next corner or tail costs at most

    J = 1+A(T+D).

Among R+1 corner visits some (i,j,w mod M) repeats. The intervening
branches recur indefinitely since the full triple evolves
deterministically. The two exponents return exactly, so the ratio
is the integer product of the r factors on the segment. Its
accelerated length is at most RJ.

In every returning segment or strip replay, multiplying the start
by c gives the next copy's start. Corresponding odd updates use
identical rational multipliers and identical numbers of halvings.
Each partial product through any intermediate even value thus
preserves the same ratio. Taking P to be the sum of the 1+s costs,
one may use

    P ≤ (1+S) max(Q,RJ),
    t₀ ≤ B + (1+S)(A(B)+RJ).

The latter even covers discovery of the repeat. This construction
is effective by tracking the stated data and the intervening factors.

If c=1, the eventual least period divides P. A periodic start
already has that least period. If c>1, each of the P positive phases
grows geometrically, so the whole orbit tends to infinity and
log(x_t)/t tends to log(c)/P. These alternatives decide boundedness
and eventual periodicity. To decide point reachability inspect the
prefix and each tail phase, testing membership in its geometric
progression by repeated exact division when c>1.

For a fixed table these decisions take polynomial time in binary
input length. The O(B) simulated steps use integers of O(B) bits
because every multiplier is fixed. The tracking lists have bounded
size and c is bounded by the largest numerator raised to the
uniform period bound. A target of b bits takes at most b successful
divisions by c>1 per phase. This is a fixed-table claim, with no
polynomial dependence asserted on the table description.

## Formal scope

[ParityStrips.lean](ParityStrips.lean) checks that every odd multiple
of d selects class d modulo 2d, including the prime-power product
above both cutoffs. The same choice holds for any multiplier table.
For an odd denominator dividing the product of numerator and input,
the output is divisible by exactly the same powers of two as the
numerator. The excursion argument, global bounds and algorithms
are paper deductions.

## What changes with the arithmetic

The simulations in [#97](https://github.com/AnarchoSystems/Collatz/pull/97)
and [#99](https://github.com/AnarchoSystems/Collatz/pull/99) use
higher binary residues to recover control even with large valuations
at both odd primes. Here the odd interior has exactly one class.
The distinction is the available residue information even with the
same odd denominator primes.

For the ordinary, mirror and +5 affine rules, odd inputs also share
one parity class. Their odd-step ratios and subsequent halving counts
vary within that class. More specifically, take p=7 and q=11 and
any odd multiple of 7^a 11^b. Each numerator 3x+1, 3x−1 or 3x+5
loses both primes immediately, whatever the input exponents. Thus
the single residue no longer gives a fixed displacement. Neither
the period bound nor the escape rate follows for these maps.
