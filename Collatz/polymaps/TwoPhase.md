# Boundedness from two odd phases

**Paper theorem.** Given distinct odd primes p,q, positive integers
a,b, a table as below and a positive start, boundedness is decidable
uniformly outside one effectively recognizable class of tables.
Equivalently this decides eventual periodicity, with the opposite
answer implying escape to infinity. The proof gives no runtime bound
and makes no claim about point reachability.

Let M=4p^a q^b. Halve even inputs, fix 1 and multiply each odd residue
class modulo M by a positive rational integral on the whole class.
Here integrality refers to the output. Each reduced denominator
divides M by taking differences of consecutive representatives,
and is odd. Write each odd multiplier as

    2^s p^u q^v r

with s≥0, u,v signed integers and r a positive integer coprime to
2pq. There is no restriction on numerator primes. After stripping
initial twos, the odd visits x=p^i q^j w, w coprime to 2pq, evolve by

    (i,j,w) ↦ (i+u,j+v,rw).

This takes 1+s steps including all forced halvings. In particular
the projected triple (i,j,w mod M) determines the next projected
triple and whether the cofactor increases.

## Test the exclusion first

The interior i≥a, j≥b has just two possible odd classes, determined
by x modulo four since x is zero modulo p^a q^b. Compute the next
odd phase by multiplying the current residue modulo four by
p^u q^v r modulo four, with inverses for negative powers.
All powers of two inserted by the branch have been removed exactly.
The resulting function on {1,3} gives the phase updates as long as
we stay in the interior.

If both phases are fixed and their respective displacements after
reordering are

    (+U,−V),   (−R,+S),        U,V,R,S > 0,

put λ=US/(VR). Exclude precisely the case λ>1 and λ nonintegral.
There is only one possible unordered pair of fixed phases, and
swapping the axes gives the same product. This finite test applies
even to phases inaccessible from the particular start. No
undecidability claim is made for excluded tables.

## Two elementary stopping tests

Simulate odd visits and store the first occurrence of every projected
triple. If a triple repeats, both exponents return and the intervening
cofactor factors have integral product c≥1. Determinism repeats all
projected choices forever. Thus every corresponding state in the
next copy is c times its predecessor one segment earlier, including
the intermediate even states because all step ratios agree. **Answer
bounded** if c=1 and **escape** if c>1. A single bit recording
whether any r>1 occurred in that segment suffices.

On interior entry one can also decide whether the orbit will stay
there forever. Follow the initial phase and one full phase cycle
(at most three steps), stopping this test on exit. If both net
displacements of that cycle are nonnegative, every subsequent
traversal stays inside by translation. **Answer bounded** precisely
if both are zero and the cofactor never increases on the repeating
part. Otherwise **answer escape**. A negative net component forces
eventual exit, so in that case simply continue simulation.
The initial phase before the repeating part need not recur.

The following observation proves completeness of the remaining
tests. On a run that never repeats a projected triple,

    i+j → ∞,

since only finitely many triples have bounded sum. This is a
statement about a putative nonterminating computation. The algorithm
does not try to recognize the last visit to a finite rectangle.

## Successive visits to a wall

Call i<a wall A with height j, and j<b wall B with height i.
Low visits including intersections are always simulated. A short
return goes from one wall to the same wall with no wall in between.
A crossing goes to the opposite wall. Use only high, unambiguous
visits for the tests below.

Let D≥1 bound the absolute displacement components. There is a
computable bound W on the number of steps to a short return from
a sufficiently high visit. Here are details constructing it.
After one step from A the first coordinate is at most a−1+D.
If still below a, count one. Otherwise, ignoring the other wall,
compute the first fall below a using the two interior phases.
There is at most one preliminary step and a phase period of at
most two. After checking these, a nonnegative net change cannot
cause a later first fall, and a negative one guarantees a finite
fall found by iteration. Take the maximum finite time including
the initial step over all these starting coordinates and phases,
and over the exchanged calculation at B. Include 1 in the maximum.
Any fall before hitting the opposite wall agrees with this
calculation.

Take L a common period of the powers modulo M of p,q and all the
r in the table beyond exponent M. It suffices to take M factorial,
since the first M+1 powers of each base contain a repetition.
For height at least

    H = M+a+b+(W+4)D+1

the high coordinate stays above both cutoffs and M throughout
the first W steps. Thus the wall, low coordinate, height modulo L
and w modulo M determine whether a short return occurs and, if so,
its entire sequence of branches, the height increment and the new
cofactor residue. Call this the wall record. There are at most
N=(a+b)LM wall records.

On consecutive high short returns, if a wall record repeats at a
strictly larger height, **answer escape**. Indeed the intervening
path repeats with that positive height difference added at every
visit. The difference is divisible by L, and the cofactor residues
agree at corresponding steps by multiplicative transport. All
height tests remain valid. Equal heights would already repeat a
triple. For a lower height continue simulation.

Consequently, on a putative infinite run without an answer, all
sufficiently late wall visits have height at least H, by divergence
of the exponent sum. They occur infinitely often by the interior
test. There must be infinitely many crossings. Otherwise a final
infinite sequence of short returns has infinitely many visits to
one record, with heights tending to infinity, forcing a stop.
Between successive late crossings there are at most N short
returns. A repeated record before the next crossing would keep
choosing short returns for as long as visits stay high, including
at the supposed departure.

## Why only two opposite directions remain

On late crossings from A to B the interior must take a bounded
first coordinate to arbitrarily large exit heights and an
arbitrarily large second coordinate to a bounded one. The initial
wall step, preliminary phase and incomplete final period have
bounded combined effect. Thus the repeated phase cycle must
have strictly positive first and strictly negative second drift.
The reverse crossings require the opposite signs. With only two
phases there must be two fixed points with the displacements
in the exclusion test. This also covers zero coordinates and a
two-cycle of phases, neither of which can supply both directions.

Mark a high A visit immediately before a crossing to B. From one
late mark to the next the first step adds (α,β) to (i,h) and the
interior takes

    k = floor((h+β−b)/V)+1

steps, ending at height i+α+Uk on B with second coordinate
h+β−Vk. The reverse crossing has the corresponding formula with
R in the denominator and S as the positive increment. Each group
of intervening short returns costs at most NW steps, so successive
marked heights satisfy h'=λh+O(1) with a table-dependent error.
When λ<1 this contradicts heights tending to infinity. Thus no
additional stopping test is required in that case.

## Replay of an observed expanding segment

For integral λ≥1, use marked records

    (i, h mod Z, w mod M),        Z = VRL.

The final stopping test uses a finite observed segment between
two A marks with the same marked record and a strictly larger
ending height. Require every wall visit in the segment to have
height at least H. Require each crossing to consist of one wall
step and at least M interior steps in its indicated fixed phase,
ending at the other wall. Require all other passages to be short
returns. All conditions concern a finite history. One may recognize
a mark retrospectively when its crossing ends, and examine every
pair of marks seen so far. **Answer escape** on such a witness.

To prove this test sound, start the first round trip Z higher with
the same cofactor residue. The first step is the same. The floor
formula inserts RL extra steps in the first interior phase. The
other coordinate increases throughout, so there is no intervening
wall. The low exit coordinate is unchanged and the B height rises
by URL. The cofactor multiplier of the interior phase is a fixed
r. Since k≥M, the powers r^k and r^(k+RL) coincide modulo M.
Thus the exit cofactor residue agrees as well. This is the reason
for including the cofactor powers in L.

All B short returns repeat with that extra height, since URL is
a multiple of L. The reverse crossing inserts UL extra interior
steps and preserves the exit cofactor residue in exactly the same
way. The new A height increases by SUL=λZ. The final A short
returns agree as well. Every wall height only increased, and each
crossing still meets its length test. The calculation works for
any positive multiple of Z. As λ is integral, it can be applied
again at the next mark without changing the modulus.

If the witness contains m round trips and its observed gain is
g>0, then g is a multiple of Z. Starting at the endpoint replays
the witness with initial increment g and final increment λ^m g.
Repeating gives unbounded heights, also when λ=1. Unboundedness
implies escape to infinity because any repeated positive integer
would force a bounded periodic tail. When marked heights repeat
exactly, the earlier triple test detects even pure cofactor growth.

On a hypothetical nonterminating run, sufficiently late crossings
all meet the length test since the departing high coordinate must
decrease to below a fixed cutoff with bounded steps. Infinitely
many late marks have the same finite record and heights tending to
infinity. They supply a witness. This last contradiction proves
termination. In particular visits just below any threshold cause
no gap in the procedure. They are simulated, and infinitely many
such wall visits would force a projected repeat.

## Comparisons

* For a table using only parity at 2, the two interior choices
  agree, so the algorithm always applies. This recovers the
  boundedness conclusion of [#100](https://github.com/AnarchoSystems/Collatz/issues/100).
  The uniform tail period and linear prefix bounds studied there
  need separate estimates.
* In the [modulus-540 examples](https://github.com/AnarchoSystems/Collatz/issues/101),
  the vectors are (−2,+1) and (+2d,−1). Thus λ=d. For d=1 the
  three endpoints give return, drainage or increasingly high marks.
  For d=2 the marks double. All four tables are included even
  though the two escaping examples lack geometric tails.
* The ordinary, mirror and +5 rules send every odd multiple of
  7^k to a value prime to 7, for any k≥1. Further halving cannot
  change this. The corresponding exponent loss is unbounded on
  a single parity class. Their additive terms invalidate the fixed
  displacement and cofactor update used at the first step.

The expanding nonintegral case is not classified. The equality
SUL=λZ still holds, but its right side need not be divisible by Z.
Iteration can require additional low digits of the starting height.
See [#107](https://github.com/AnarchoSystems/Collatz/issues/107)
for a specific rational-base question.
