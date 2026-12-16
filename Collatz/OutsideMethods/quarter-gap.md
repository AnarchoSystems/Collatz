# A quarter-unit gap for the full cycle denominator

Informal proof, 16 December 2026. A full-denominator alternative to
[testing a proper divisor](compensation-shadow.md). Write ||x|| for
distance to the nearest integer. Fix a binary word w of length t and
positive weight a with D=2^t−3^a>0. For its rotation at i let C_i be
the [ordinary correction](splice-syndrome.md). Given a positive odd
translation b, the associated rational lap is x_i=b C_i/D. Its
denominators are odd, and the shortcut branches are prescribed by w.
A single integer entry forces all entries to be integers.

## The gap

    D divides b C_0   iff   max_i ||b C_i/D|| ≤ 1/4.

In particular for b=1 it suffices to find one rotation in the open
middle half of the unit circle to exclude a proposed integer lap.
A proof for all nontrivial ordinary words is missing.

**Proof.** Put s_i=3 on odd steps and 1 on even steps. The centered
errors e_i from nearest integers obey 2e_(i+1)−s_i e_i in Z.
Suppose |e_i| ≤ 1/4 throughout. Equality at 1/4 is impossible by odd
denominator. If the integer difference is nonzero then
s_i |e_i| ≥ 1−2|e_(i+1)| > 1/2 > 2|e_(i+1)|. Otherwise the two
magnitudes agree. Consequently |e_0| ≤ (3^a/2^t)|e_0|. This forces
zero. Equivalently a nonintegral lap must have a step expanding the
error faster than the homogeneous multiplier. Its output has
absolute error greater than 1/4.

The contraction hypothesis matters. For the mirror through 5 the
clock is expanding and this proof does not apply. The argument works unchanged on
rational laps of either sign when the product contracts.

## Sharpness even with finitely many checks on the translation

For any fixed M there are primitive words and positive odd b=1 mod M
whose peak is strictly above 1/4 and tends to 1/4. Exactly two dates
exceed 1/4. This is a result for varying b.

Take n,a with ρ=3^a/2^n approaching one from below and
gcd(2^(2n)−3^(2a),M)=1. To arrange this let L be a common multiple
of the orders of 2 and 3 modulo the part of M coprime to six (use
one for the trivial part). Take n=Lj, a=1 mod L. The fractional parts
of j log₃2 approach the target 1/L from above modulo one by density
of irrational rotation, so n log₃2−a can tend to zero from above.
The denominator is −8 modulo that coprime part and is prime to six.

Use two length-n, weight-a halves U,V ending in 1. Start U with
00001 and V with 00010. Use the same middle n−6 letters having
prefix counts floor(j(a−2)/(n−6)). For sufficiently large n every
nonempty proper prefix of either half has multiplier below one.
Indeed through position five this is immediate. Thereafter the
linear interpolation of odd counts between (5,1) and (n−1,a−1)
lies strictly below j log₃2 and rounding is downward.

Put B=2^n, A=3^a. For w=UV we have

    D=(B−A)(B+A),     C_0=A C(U)+B C(V).

Modulo B+A the correction equals B(C(V)−C(U)), a unit because
the adjacent swap changes the correction by a signed product of
powers of two and three. The two odd factors B±A are coprime.
Thus gcd(C_0,D) divides B−A. Solve

    b C_0 = (B/2)(B−A) mod D

and impose b=1 mod 2M by CRT. This gives initial centered error
E=B/(2(B+A))=1/(2(1+ρ)). Propagate homogeneously within the first
half and subtract 1/2 at its last step. The result is ρE−1/2=−E.
Use the opposite errors on the second half. These are valid errors
modulo one. To justify uniqueness with the prescribed initial value,
two periodic solutions with that value differ after i steps by a
dyadic class killed by 2^i, and also by 3 to the number of remaining
odd steps since they meet again. Hence they agree. Through position five all nonempty prefix
multipliers are ≤ 1/2. In the middle their logs lie below the chord
whose endpoint multipliers are 3/32 and 2ρ/3. Thus every interior
error is at most 2E/3 < 1/4 for ρ sufficiently close to one.
The only two peaks are at positions zero and n. A shorter period
would have to exchange them, which is impossible since U differs
from V. The peak E tends to 1/4.

## Precision budget for adaptive tests

Keep w fixed. Let d=D/gcd(D,C_0)>1. Consider a deterministic procedure
which knows w and sees b only through threshold questions

    Is ||b C_i / D|| ≤ 2^(−k)?

It can choose dates and positive integer precisions k adaptively.
Charge k bits of precision per question. This measures the tolerance,
not the number of bits in a yes/no answer or the running time of
integer arithmetic. One can give b mod M for free when gcd(M,d)=1.

**Exact cost.** On the all-yes path for b=1 mod M the minimum total
precision for a universally correct procedure is ceil(log₂ d).
Here b ranges over positive odd translations congruent to 1 modulo M.

For the lower bound include a positive odd multiple of d congruent
to 1 mod M, which exists by CRT. It is an integer lap. Suppose
the queries on this path have total cost K<log₂ d. For each
h=0,...,d−1 put the fractional parts h C_i/D at the queried dates
in half-open bins of widths 2^(−k). There are at most 2^K signatures.
Two coincide. Their positive difference u<d passes every query.
Lift u modulo d to a positive b=1 mod 2M. This preserves the answers
since d C_i/D is integral at every date. It fails integrality since
d does not divide b. Thus even adaptive choices cannot distinguish
the two laps. For the upper bound query date zero with ceil(log₂ d)
bits. The tolerance is strictly less than 1/d since d is odd.

This proves a lower bound of ceil(log₄ d) quarter tests. On the
[large-denominator family](compensation-shadow.md) it is at least
t/8. This statement concerns an oracle for varying b. If the actual
translation is known, in particular b=1, no such query lower bound
follows. Direct modular arithmetic remains available.

## A unit-translation control

The primitive words (10)^m 0 have period 2m+1 and weight m. Put
r=(3/4)^m. At b=1 the starting value is (1−r)/(2−r) by composing
the two-step map x ↦ (3x+1)/4 and a final halving. It lies strictly
between zero and one. The paired inputs are 1−u_j with
u_j=(3/4)^j/(2−r), followed by 2−3u_j/2. For m≥3 and j≥5,
u_j < 1/6. Thus at most 11 dates fail the quarter test, including
the final halving. The smaller m are automatic. A uniform random
sample of o(t) dates therefore misses all failures with probability
tending to one. The same holds for any fixed schedule of o(t)
positions under a uniform rotation. These laps approach the trivial
cycle for much of the word. They have small minima and low complexity.

[Finite adversarial checks and the precise stopping point](../../obstructions/quarter-gap/).
