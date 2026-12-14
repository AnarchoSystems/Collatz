# Linear least periods with two odd control residues

**Paper theorem.** Let p,q be distinct odd primes and a,b positive
integers. Fix a positive multiplicative residue map modulo
M=4p^a q^b that halves evens and fixes 1. Thus on each odd class
it multiplies by a fixed positive rational with integral output on
that whole class. There is a constant C for this table such that
every periodic x has least period at most

    C (1+log₂ x).

This order is sharp. Moreover the set of least periods realized by
positive integers is a finite set together with finitely many
arithmetic progressions. Whether the set is infinite is uniformly
decidable from the table. The proof does not give a uniform algorithm
for the finite exceptional set or C. No Lean verification is claimed.

## Reduce a cycle to two coordinates

A reduced denominator divides M by considering consecutive
representatives of its class. On odd classes it is odd. Write
the multiplier as 2^s p^u q^v r with s≥0, u,v signed integers
and r a positive integer coprime to 2pq. From an odd state
p^i q^j w, with w coprime to 2pq, the next odd visit costs
1+s original steps. It adds (u,v) to (i,j) and multiplies w by r.
Along a cycle w must be constant, so every used r is one. Henceforth
ignore paths once they use any other r. Every positive cycle visits
odd states, and its original least period is the sum of these costs
up to the first odd return.

Fix w modulo M. On a cycle equality of the pair (i,j) means equality
of the odd state. The pair and the fixed residue of w determine
both the displacement and cost. Let D≥1 bound the absolute coordinate
changes in one odd step, and let S bound the costs. All constants
below may depend on the table.

**Finite exceptions.** For any fixed H, cycles visiting i+j≤H
contribute only finitely many least periods. There are finitely many
such pairs and cofactor residues. Each determines a unique subsequent
projected path up to any disallowed r. If it returns on a cycle,
its first return and the costs up to return are determined. This
argument applies to any fixed enlargement of H. It does not decide
whether an arbitrary such path returns. We will discard this finite
set of periods whenever a sufficiently high threshold is needed.

## Interior and boundaries

Call i≥a, j≥b the interior. Here the odd residue is determined by
the residue modulo four, since the value is zero modulo p^a q^b.
The two possible phases are 1 and 3. The next odd phase is obtained
by multiplication by p^u q^v modulo four, using inverses for negative
powers. Removing 2^s cancels the exact power inserted by the
multiplier. No higher binary digit is needed. Thus during any stretch
of interior steps, phase follows a function on two points. A disallowed
branch may be treated as terminating the path.

If a cycle stays in the interior, its phase is periodic from the
start. The displacement summed over a phase period must be zero,
since a nonzero translation cannot return after any positive number
of repetitions. This gives at most two odd steps per lap.

For all other cycles take successive visits to the boundaries

    A: i<a, with height j,       B: j<b, with height i.

By the finite-exception observation we may throughout require the
height at each boundary visit to exceed any sufficiently large
fixed constant. In particular A and B are disjoint along such
cycles. Call a passage to the same boundary a short return and a
passage to the other a crossing. There is no intervening boundary
visit in either definition.

**Short returns have bounded length.** Starting at A, take one
step. Either it returns immediately or the path enters the interior
with i≤a−1+D. Follow just i and the interior phase, ignoring the
other wall. For each of these finitely many initial pairs, the
first fall below a, if it happens, takes a fixed finite time.
Equivalently, after at most one preliminary step the phase repeats
with period one or two. Nonnegative net i displacement then permits
a first fall only within the first traversal, and negative net
displacement gives a fall in bounded time from this bounded entry.
A disallowed branch cannot prolong a valid path. The same argument
applies at B. Take U≥1 bounding the full lengths of short returns.
In particular the height changes by at most DU on each.

The powers of each prime modulo M are eventually periodic by finite
iteration. Choose L a common period beyond a common threshold.
For sufficiently high starting heights, a short return, its cost
and its displacement are determined by the low coordinate, the
height modulo L and w modulo M. Indeed the starting residue is
determined, and during U steps the high coordinate stays above both
its cutoff and the periodicity threshold. This finite record also
decides whether there is a short return by time U. On the cycles
being considered the only alternative is a crossing. There are
at most N=(a+b)L M such records on the two boundaries together.

In a run of short returns before a crossing no record can repeat.
Otherwise the deterministic sequence of records on the cycle would
repeat without ever choosing the crossing. Thus there are at most
N short returns in such a run. On a cycle with only short returns
the record sequence itself has period at most N. Over one record
period the height translation must vanish by periodicity of the
actual height, giving original period at most SNU. This argument
accounts for any number of exits from and reentries into the interior.

## Why crossings force two fixed phases

If there is a crossing, both directions occur cyclically. In an
A-to-B crossing starting at height h, the first step enters the
interior with bounded i and j=h+O(1). The interior segment must
lower j by h+O(1) and raise i to a large exit height. In particular
its eventual phase cycle must have strictly negative j drift and
strictly positive i drift. Indeed, the preliminary part and final
incomplete phase period change either coordinate by at most 3D,
and full traversals with a wrong sign cannot supply the needed
change. Increase the fixed exclusion threshold to exceed those
bounds on both sides. A direct jump across both cutoffs is then
also impossible.

The reverse crossing requires the opposite strict signs. A function
on two phases can provide both only when both phases are fixed.
Thus on every interior step of the respective crossings the vectors
are constant, say

    A to B: (+u,−v),       B to A: (−r,+s),

with u,v,r,s positive. Here the letters denote displacement sizes.
This argument needs both large entrance and large exit heights.
A trajectory losing both counters into a bounded corner was already
covered by the finite-exception observation.

## The exact round trip

Mark visits at A immediately before a crossing to B. From one mark
to the next there are two crossings and boundedly many short returns.
At the first mark write (i,h) for the coordinates. The first step
adds (α,β), determined by the finite boundary record. The number
of ensuing interior steps through arrival at B is exactly

    k = floor((h+β−b)/v)+1.

Indeed the other coordinate increases and this is the first time
the decreasing coordinate is below b. The B height is i+α+uk,
and its low coordinate is h+β−vk. Hence the B height is
(u/v)h+O(1). The reverse crossing has the corresponding formula
with r in the denominator and s in the numerator. The bounded
short returns contribute O(1). Successive marked heights satisfy

    h' = λh+O(1),       λ = us/(vr),

uniformly. If λ differs from one, all sufficiently high marks
strictly change in the same direction, impossible on a cycle.
All remaining cases of that kind are finite exceptions.

Suppose λ=1. Put Z=vrL. The exact round-trip rule at large
marks has the form

    (i,h) ↦ (i',h+δ),

where i' and δ depend only on (i,h mod Z,w mod M). To check this,
increase h by Z. The first branch is unchanged and k increases by
rL. Thus the low coordinate at B is identical and the B height
increases by urL, a multiple of L. Every short return there makes
the same choices with that same height increment. The reverse
crossing then takes uL extra interior steps. Its low coordinate
at A is unchanged and its height increases by suL=Z. All final
short returns at A agree as well. This calculation also shows
that the stretched passage exists starting from any such valid
high passage. Extra interior steps use the same fixed phase and
remain between the same two walls until the indicated exit.
The same reasoning compares two marks separated by any multiple
of Z. In particular there is no need to enlarge the modulus on
successive round trips.

There are at most aZM marked records. On a cycle the records are
periodic from the outset. Summing δ over one record period gives
zero, since repeating it otherwise contradicts return of the actual
height. Thus one record period already returns the original state,
and the first such period gives the first marked return. A return
to the starting mark cannot occur at an unmarked visit since the
marking condition is determined by the trajectory in both cases
(the visit is at A and its next boundary is B).

## Any starting phase and the period spectrum

Let h be the height of one mark. There are boundedly many round
trips, so all marked heights are h+O(1). Heights on B are
(u/v)h+O(1), including the bounded short returns there. During
the long first crossing vi+uj is constant after the first step,
and during the reverse crossing si+rj is constant after the first
step. Both forms have positive coefficients. Thus at every odd
visit i+j is bounded below by a positive constant times h minus
a fixed constant, even midway through a crossing. Each trip takes
O(h+1) steps by the floor formulas and bounded costs. The full
period is O(h+1), hence O(1+log₂ x) at every odd start on this
cycle. An even start is at least its next odd value, giving the
same result. Enlarge the constant for all bounded and exceptional
periods.

For the additional assertion fix a marked record which occurs on
a cycle wholly above the chosen exclusion threshold. Take its least
such marked height h. Holding w fixed, replace h by h+Z. The
calculation above constructs a cycle with exactly the same marked
records and the same number of round trips before first return.
Every original boundary height only increases. Along the extended
interior legs the old points have one coordinate increased until
the extra steps, and during the extra steps the increasing
coordinate is at least its old exit value while the decreasing
one is at least its old exit value. Thus the enlarged cycle also
avoids the excluded corner. In detail the return-leg height
increment is urL and the outgoing one is Z, so the extra steps
in each case consume exactly that increment.

If the record period is m and the original costs of the two fixed
interior branches are c₁,c₂, the least period rises by exactly

    m (rL c₁ + uL c₂).

The first return remains the first because the first record
period is unchanged. Iteration gives all larger heights in the
residue class. Conversely any cycle with that record at the same
height and cofactor residue follows the same projected path, so
gives the same period. Taking the finite union over records and
adding the bounded exceptional periods proves the assertion.

## Deciding whether periods are unbounded

The exceptional periods need no bound for this decision. If the
interior does not have the two required fixed phases with opposite
transfer signs and λ=1, the preceding argument gives boundedness.
Otherwise build a finite partial graph on the marked records.
Use only unit residues w modulo M, all realized by positive
cofactors. For a record of height residue h₀ use the symbolic
height h₀+Zt for sufficiently large integer t.

Here is an explicit way to compute edges. At A, the height has
positive slope Z in t. Thus the residue is fixed for large t by
the common power period L. At a boundary take one step. If still
at the same boundary, this is a short return. Otherwise the low
coordinate has entered the interior and remains bounded at entry.
If the interior heads back to the same wall, compute its first
exit by decreasing this bounded coordinate. If it heads to the
opposite wall, use the crossing formula. Discard paths using a
cofactor increase. Each short return changes the high coordinate
by a constant. The forward crossing changes its slope from Z to
urL and the reverse crossing restores Z, so the floor remainders
and all boundary decisions really are independent of t.

Require an immediate crossing from the proposed mark, then at most
N short returns on B before the reverse crossing and at most N on A
before the next mark. Reject if a required crossing fails to appear.
This finite computation determines the next record and the integer
height change δ. All tests are on constant data or affine expressions
for sufficiently large t, with computable cutoffs. In particular no
simulation of an unknown-length low orbit is involved.

Check this graph for a directed cycle whose edge changes sum to
zero. Any such cycle gives genuine returns for all sufficiently
large starting heights in its class. Only finitely many offsets
occur in one lap, so choose the height above every edge cutoff
after allowing for these offsets. Use the same cofactor throughout.
The first record return is the first state return on a simple graph
cycle. The stretching formula then supplies unbounded periods.
Conversely an unbounded collection must contain a high marked cycle
above all these fixed cutoffs, by finite exceptions and the bounds
for noncrossing cycles. Its record cycle passes the test.
Thus one can decide unboundedness even though the proof has no
uniform stopping test for the exceptional paths.

## Sharpness and scope

Here is the return example of [#101](https://github.com/AnarchoSystems/Collatz/issues/101)
directly. Use modulus 4·27·5 and halve evens. For odd x congruent
to 1 modulo four multiply by 5/9 if 9 divides x, and by 3 if
5 divides x but 3 does not. For x congruent to 3 modulo four
multiply by 9/5 if 5 divides x, otherwise by 1/3 if 3 divides x.
Fix unmatched inputs. From 9^n with n≥1, n transfers lead to
5^n, multiplication by 3 reverses the direction, n transfers
lead to 3·9^n and one division by 3 returns. Interior points either
contain 5 or have odd 3-exponent. The least period is 2n+2 and
the input has floor(n log₂ 9)+1 bits.

For each fixed table the bound implies a polynomial-time test for
pure periodicity by running through a hardwired integer multiple
of the input bit length. The intermediate bit lengths are linear
since the multipliers are fixed. The proof gives no uniform way
to choose this integer from the table. In particular it leaves open
a uniform test, and it does not decide eventual periodicity or
escape from an arbitrary start.

The ordinary, mirror and +5 rules have an additive term. At odd
multiples of arbitrarily high powers of 7 they lose the entire
7-exponent in one odd jump. The bounded-displacement analysis
therefore gives no corresponding bound for their cycles.
