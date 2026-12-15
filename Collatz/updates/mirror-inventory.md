# A power bound on shortcuts around a mirror shadow

How often can a smaller positive start join an orbit imitating the
negative cycle through −5, with a limited number of extra odd steps?
This sharpens the [uniform sparsity estimate](../../obstructions/ternary/TERNARY.md)
from a logarithmic saving to a power saving, including budgets growing
proportionally to log N.

**Paper results with a [Lean injection](../../obstructions/ternary/MirrorInventory.lean).**
Use the ordinary shortcut map T, its mirror M with −1 in place of +1,
and binary logs. Let J count odd inputs. A positive integer D succeeds
at budget H ≥ 0 if for some natural x,z,k,n,s,

    3^D divides x,     x+5 = 2^(3n) k,     k ≥ 22,
    z < x,             T^s(z) = T^(3n)(x),   J(z,s) ≤ 2n+D+H.

All witnesses can vary with D. In **every** interval of N consecutive
positive integers, the number of successes is

* O_H(N^0.88) for each fixed H,
* O((1+H)^5 (3/2)^(0.95 H) N^0.9492) uniformly in H for N ≥ 2.

Thus even H ≤ 0.091 log N leaves a vanishing fraction. If only
witnesses with an escaping auxiliary seed as below are counted, the
uniform exponent 0.9492 improves to 0.88, allowing H ≤ 0.215 log N.
No existence of successes at large D follows.

## 1. Two clocks

By [partner_from_meeting](../../obstructions/ternary/Excess.lean),
there are a seed 1 ≤ w < W = 5(3/2)^H, integers i,r,u, and m such that

    v = T^i(w),    J(w,i) = D,      2^(i+r) < 3^D (3/2)^H,
    u+v = 5·2^r,   M^(3m+r)(u) = 5,   J_M(u,3m+r) = 2m.

Here u is positive by the actual construction (the suffix partner
is ≥5, or just use the mirror endpoint). Trim full final mirror laps
using [trim5](../../obstructions/ternary/Partners.lean) so this is a
first hit, reducing m if needed. Then m ≥ 1 since an all-even path
would give v=0. Define

    A_D = 2^i v/3^D,      y_D = v/2^r.

For a fixed seed and one observation per successful D using it,
log A_D is nondecreasing in D between 0 and B = log W. Indeed each
additional odd input x multiplies A by 1+1/(3x), while halving leaves
it unchanged. Also

    D log 3 = log y_D − log A_D   mod 1.                          (1)

The first-hit condition gives a much sharper approach to 5 than
bounding each mirror odd factor by its worst case. The 2m odd inputs
z on the mirror path are distinct and ≥ 7. Hence

    u / 2^r = 5 (8/9)^m ∏_z (1−1/(3z))^(−1) ≤ C (8/9)^m.          (2)

To see the uniform constant, on any distinct mirror segment the
number F(Y) of inputs ≤ Y is O(Y^θ), θ = H₂(1/log 3) < 0.95
(binary entropy). Take k = ceil(log Y). Except for k terminal dates,
advance these occurrences by k. At most F(Y/2) end below Y/2.
The others need ≥ (k−2)/log 3 odd steps since the correction is
negative. The binomial tail gives O(2^(θ k)) words, each specifying
a single residue mod 2^k by the odd slopes. Recursion gives the
bound. Dyadic summation bounds ∑ 1/z. No uniformity over different
terminal values is needed.

## 2. Long mirror paths

For m > L, (2) puts log y_D in an arc of length O((8/9)^L)
about log 5. This holds for all large L. For one seed, (1) gives

    count ≤ O(N (8/9)^L + N^0.87 + (1+B) N^0.65).                (3)

Indeed take the first convergent denominator Q ≥ N^0.13 for log₂ 3.
Then Q = O(N^0.65) by the two-logarithm bound of
[Bondareva, Luchin and Salikhov, Theorem 1](https://www.mathnet.ru/eng/cheb619)
(see also [paper 210, §1](https://rstation.ai/problems/collatz/papers/210)).
We only use distance from q log₂ 3 to the nearest integer ≫ q^(−5).
In a block of Q consecutive D the rotation is within 1/Q of a
translated Q-grid in permuted order. Enlarge the arc by the variation
of log A_D within the block of observations. Thus at most
O(1+Q((8/9)^L + variation)) dates qualify. The variations sum to at
most B and the last partial block can be completed for the grid count.

## 3. Short mirror paths on a distinct orbit

Put z=M^r(u) and a=J_M(u,r). The complementary starts v and u have
the same parities through r steps since their sum is divisible by 2^r.
Consequently

    M^(3m)(z) = 5,     a = 2m − J_M(z,3m),
    T^(i+r)(w) = 5·3^a − z,      J(w,i+r) = D+a.                 (4)

For a fixed seed with distinct orbit, m and z therefore determine D.
This is the injection checked by Inventory.encode and Inventory.unique.
Inventory.fromSuccess supplies the code from the repository definition
of success. The numerical estimates below are separate.

There are O(c^t) positive z with M^t(z)=5 for c=1.3336. Here is a
reproducible integer certificate for the tree bound, using the
finite-residue comparison method of [paper 47, Theorem 5](https://rstation.ai/problems/collatz/papers/47).
Use n=3^14. On residues coprime to 3 put v_0=1 and keep all other
entries zero. With indices reduced modulo n, on the units set

    v_(j+1)(x) = v_j(2x)
      + [x ≡ 1 mod 3] max_{h=0,1,2} v_j((2x+1)/3 + h n/3).

The maximum term is omitted for x ≡ 2. The minimum over the units of
13336 v_70 − 10000 v_71 is **38238112**. These recurrences and the
minimum specify the entire check with integer arithmetic. The vector
v_70 is strictly positive on units. The two inverse branches are
2x and, when integral, (2x+1)/3. A unit parent has one actual lift
in the maximum, so total weight of its unit children is bounded by c
times its weight. Iteration bounds the unit count. Once a path enters
a multiple of three it has only the doubling child, so summing over
the date of first exit gives the same order for all nodes.

Thus m ≤ L costs O(c^(3L)) per escaping seed. Set L to the floor
of 0.12 log N / log(9/8). Since c^9 < (9/8)^22, (3) and (4)
give O((1+B) N^0.88). For a fixed H there are only finitely many
bounded seeds to consider. Each supplies finitely many D since
on an eventually periodic orbit the log A increments on the odd
clock are bounded below by a positive constant. This proves the
first assertion without excluding any hypothetical cycles.

## 4. Repeats and compression of the seeds

For an arbitrary seed, (4) gives an input ≤5·9^L within 2L additional
odd steps for m ≤ L. The next odd input is at most that large and
contributes ≫ 9^(−L) to log A. In each residue class of D mod 2L+1
these charges are disjoint up to the last observation, so the cost
is O((1+L)(1+B·9^L)). Choose L to be the floor of
0.0508 log N / log(9/8). Since 9^508 < (9/8)^9492, the logarithmic
factor is absorbed by the strict power margin. Together with (3)
this costs O((1+B) N^0.9492) per seed.

Finally, many seeds share a tail, and only the initial time, odd
count and landing value matter for its observations. Here is an
elementary compression argument, compare the sharper interval theorem
in [paper 28](https://rstation.ai/problems/collatz/papers/28).
Start with bound Y = 2^ceil(log W). For k=log Y sufficiently large,
advance by k steps. Stop if the endpoint exceeds Y/2. Otherwise halve
Y and repeat, stopping unconditionally at bounded Y. At a stop above
Y/2 we have ≥ (k−3)/log 3 odd steps in that stage because the endpoint
is at most 3^a Y/2^k + (3/2)^k with a odd steps. Thus there are
O(Y^θ) possible landing values by the same word count as in §1.
Summing the geometric series gives O(W^θ) possible endpoints.
Time is determined by the stage and the total odd count is O((1+B)^2).
Even counting stages separately gives O((1+B)^3 W^θ) triples.

Discard D up to the maximum initial time, O((1+B)^2) values.
All later observations for seeds in one triple can be read on one
representative with exactly the same clocks, states and log A.
For the distinct-orbit version use an escaping representative.
This proves the stated uniform bounds with room in the polynomial
factor.

## Sign and limitations

Opposite unit corrections cancel through the common parity segment
in (4). The mirror also supplies the cycle 5,7,10 and the factor 8/9
per lap, while the positive correction gives the increasing ordinary
clock. Swapping the signs loses that mirror target and reverses the
clock gain. Replacing just +1 by +5 leaves an uncancelled correction
and breaks the code. These are restrictions on a specific meeting
strategy. They do not force a smaller meeting on an escape or rule
out a nontrivial ordinary cycle.
