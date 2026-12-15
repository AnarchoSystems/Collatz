# How much overlap can a fixed parity word force or permit?

15 December 2026. The owner authorized direct publication of verified
milestones on main for this investigation.

[SharpCylinder.lean](../SharpCylinder.lean) gives an exact answer in
divisibility order. Fix x > 0 and k. Sample two nonempty lists of sites
(i,u), observing T^i(x + 2^k(u+z)) for a common variable z ≥ 0.
Every cross pair must have distinct cuts at most k and an odd earlier
input. For cuts i < j, write X,Y for the earlier and later observations
at z = 0 and a for the number of odd steps between the cuts on x.
Enter D = |3^a X − 2^(j−i) Y| in that cell.

**Checked in Std.** A number K is divisible by the gcd of the two
list products for every z iff it is divisible by every row product
and every column product of D (exact_bound). For cuts 0,t and copy
indices ri,rj this gives exactly the [signed factors](diagonal-product.md)
|C + B(j−i)| (staggered). For x=t=r=1 and i,j from 0 to 4, the LCM
is 185910725 versus 929553625 for the diagonal product. The factors
5 and 25 are eight diagonals apart, so no pivot pays both.

The scaled difference stays constant as z varies. Its absolute value
is odd and prime to three, because the earlier state is odd and the
later one has passed an odd step. Every site varies with slope supported
on 2 and 3. Thus any row product can divide its pivot at some z. Each
cell then divides the opposite observation, so the entire row divides
both products. Columns work symmetrically. The converse uses
[pivot](../DiagonalProduct.lean). This proof allows different witnesses
for different pivots.

**Single trajectories.** Setting every copy index to zero makes D the
exact [segment correction](../PRIME_REUSE.md). The bound is sharp over
all lifts even with the two lists on one trajectory. On paper the same
argument works for translations coprime to six, with D scaled by the
absolute translation on a single trajectory. The mirror reverses the
correction sign across copies. For +5 the factor five matters already at
the fixed odd phase 5. For +3 the later state can be a multiple of three,
so the unit argument fails.

Sharpness over lifts gives no lower bound for a prescribed lift. At cuts
0 and 4 the ordinary cycle through 1 has D = 7 and gcd 1. The mirror
returns from 5 in three steps and from 17 in eleven, and +5 returns from
19 in five. The same divisibility test allows these returns. A cycle
fixes its representative by closure. Escape requires compatible choices
at all depths for one finite start.

The [December 14 conditional insertion draft, §6](https://www.stevenheilman.org/~heilman/papers/one_third_two_third.pdf)
conditions on a fixed exterior order and counts legal insertions with
equal weights. Its reductions are presented for review. The analogous
finite experiment here fixes the word and varies z over a full period.
It cannot assign uniform weights to the visits of a single orbit.
Can the size of the least lift realizing a large overlap obstruct
repetition near a cycle minimum?
