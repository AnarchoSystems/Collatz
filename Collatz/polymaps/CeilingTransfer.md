# A stopped ceiling recurrence in two prime exponents

**Paper result.** For any fixed subset F of the residues modulo 8
there is a positive multiplicative residue map of modulus 4·3^16·5
that halves evens and fixes 1. Starting at 9^n with n≥1, it reaches
a fixed point exactly when some iterate of

    f(n) = ceil(3n/2)

including n itself lies in F modulo 8. Otherwise it tends to infinity.
On every such escape the set of subsequential limits of log(x_t)/t
is the full interval [log(5)/5, 4 log(3)], using natural logarithms.
The empty mask gives unconditional examples of this growth.

For F={3,7}, escape is necessary for a Mahler Z-number in [n,n+1).
For F={1,3,7}, escape is sufficient. The two tests leave a gap.
We do not establish existence, nonexistence or undecidability.

## Whole residue table

Halve even x. For odd x congruent to 1 modulo four use the following
rules in order.

1. If 3^16 divides x, multiply by 5/3^16.
2. Otherwise the exact exponent of 3 is readable. If it is 2r,
   0≤r<8, and either 3 or 5 divides x, fix x when r belongs to F.
   For r outside F multiply by 3^(1+2f(r)−2r).
3. Fix all remaining inputs.

For x congruent to 3 modulo four, multiply by 3^24/5 if 5 divides
x. Otherwise divide by 3 if possible, and fix x if not.

All tests are determined by the stated modulus, each denominator
divides the guarded input and the turn exponent is positive and odd.
The divisibility condition in rule 2 keeps 1 fixed. On the encoded
orbits every output is odd, so halving never alters their phase.
We make no assertion about the interpretation of general cofactors.

## Exact transfer

Write n=8q+r, 0≤r<8. On 3^i 5^j the phase is 1 modulo four
exactly when i is even. At times l=0,…,q from stage entry the
exponents are

    (16(q−l)+2r, l).

The state at time q is fixed forever if r belongs to F. Otherwise
the turn gives (1+2f(r),q). This also works for q=0 since n≥1.
The new first exponent can be 23. Its exact value is no longer
needed. The phase is 3 modulo four and each return-leg step keeps
it there. At times q+1+l, 0≤l≤q, the exponents are

    (1+2f(r)+24l, q−l).

The final division by 3 restores phase 1 with second exponent zero
and first exponent

    24q + 2f(r) = 2 ceil(3n/2).

Thus a successful stage takes 2q+2 steps. Its only entry with
both even first exponent and zero second exponent before the next
stage is the start. In the case q=0, the turn still separates the
two starts. In an infinite run the successive parameters
n_k=f^k(n) grow at least as fast as (3/2)^k n. The minimum of a
successful stage is 3^(2r)5^q, since the outward multiplier is
below one, the turn and return steps increase, and the next start
exceeds the old one. Thus the full orbit escapes. In a stopped
run the first forbidden turn is the first arrival at a fixed point.
No longer cycle can occur from these seeds.

## Growth on escape

Put q_k=floor(n_k/8), and let t_k be the entry time to stage k.
Writing ε_j=n_j mod 2 gives the exact identity

    n_(j+1)−n_j = (n_j+ε_j)/2.

Summing shows Σ_(j<k) n_j = 2(n_k−n)−Σ_(j<k) ε_j. Consequently

    t_k = Σ_(j<k) (2q_j+2) = n_k/2 + O(k+n) = 4q_k + o(q_k).

For q=q_k>0 and s=l/q, divide each logarithm and its elapsed
time from the original start by q. The normalized rates on the
two legs differ uniformly by o(1) from

    ((1−s)16 log 3 + s log 5) / (4+s),
    ((1−s) log 5 + 24s log 3) / (5+s).

The bounded remainder and the turn contribute O(1/q) after
division. The first expression decreases from 4 log 3 to
(log 5)/5. The second increases back, since 120 log 3 > 6 log 5.
The meshes become dense and all states are covered. This proves
the interval claim. In particular there is no eventual relation
x_(t+P)=c x_t with fixed P>0 and c>0 on escape, since that would
give a single limit (log c)/P.

## Two masks for Mahler's problem

**Known background.** [Mahler (1968)](https://ems.press/books/dms/252/4994)
asks for positive ξ with fractional part of ξ(3/2)^k strictly
below 1/2 for all k≥0. Write g_k for the integer part and z_k
for the fractional part. From an even g_k the next integer part
must be 3g_k/2, since (3/2)z_k<3/4. From an odd g_k the half-unit
in (3/2)g_k must be rounded up to keep the next fractional part
below 1/2. Thus g_(k+1)=f(g_k). Starting at zero would force all
integer parts zero, impossible for positive ξ. The following
tail expression gives the uniqueness for a prescribed integer part.

For the orbit n_j above put

    Z_k = Σ_(l≥0) ε_(k+l) (2/3)^(l+1) / 2.

This is forced by z_k=(2/3)(z_(k+1)+ε_k/2) and boundedness of
the remainder. Conversely the series satisfies the same recurrence,
so ξ=n+Z₀ gives ξ(3/2)^k=n_k+Z_k by induction. It works precisely
when all these tails are strictly below 1/2.

* Two adjacent ones give Z_k≥1/3+2/9>1/2. An odd integer and its
  successor under f are both odd exactly at residues 3,7 modulo 8.
  Hence any such ξ requires escape for the first mask.
* Avoiding 1,3,7 forces every odd value to be 8h+5. Its next
  values 12h+8 and 18h+12 are even. Thus successive ones are at
  least three places apart and every Z_k is at most
  (1/3)/(1−8/27)=9/19<1/2. Escape for the larger mask therefore
  supplies ξ by the series.

In particular stopping for the first mask rules out that integer
part. Stopping only for the larger mask gives no such conclusion.

## How many parameters survive a finite test?

The first m parity digits of the ceiling orbit are in bijection
with residues n modulo 2^m. Indeed adding 2^m changes the jth
value by 3^j 2^(m−j) for 0≤j≤m by induction. Thus each additional
bit preserves the previous parities and flips the next one.
With F={3,7}, surviving k stages asks for no adjacent ones in
k+1 digits. The number of such strings of length m is A_m with
A₀=1, A₁=2 and A_m=A_(m−1)+A_(m−2), by splitting at the initial
digit. The exact surviving fraction over a complete parameter
period is A_(k+1)/2^(k+1). For the larger mask it is at most this.
Both escaping parameter sets therefore have natural density zero.
This counts exponents n, with no conclusion that either set is empty.

## Formal scope

[CeilingTransfer.lean](CeilingTransfer.lean) checks the recurrence
and strict growth, both mask equivalences, the exponent identity,
the positive odd turn increment and the arithmetic invariant
y ↦ 1/3 + (8/27)y for the bound 9/19. The orbit construction,
limit set, infinite tail argument and density deduction are on
paper. See the [literature comparison](../../obstructions/LITERATURE.md#stopped-ceiling-transfers-2026-12-14).

## Scope

Unlike the integer transfers of [#101](https://github.com/AnarchoSystems/Collatz/issues/101),
the round-trip factor is 3/2. A difference of 8 in the parameter
changes the next parameter by 12, losing one binary digit of
agreement. This is the excluded case of [#106](https://github.com/AnarchoSystems/Collatz/issues/106).
The example embeds a stopped recurrence. It does not settle the
decision problem for that class.

The ordinary, mirror and +5 affine rules have a varying odd-step
ratio (3+b/x)/2, with b respectively 1,−1,5. At any positive odd
multiple of 3^17 their output loses all factors of 3, whereas
the outward transfer here removes exactly sixteen in phase 1.
No simulation or escape conclusion for those affine rules follows.
