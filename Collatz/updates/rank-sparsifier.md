# Multiplicative rank from two approximately recovered cuts

15 December 2026. **Paper proof using an external sparsification
theorem.** How small a multiplicative group can account for a
positive fraction of one trajectory, including a single escaping
trajectory from a fixed small start?

## Result

Let y_0,...,y_(t−1) be distinct successive positive shortcut states.
Fix δ > 0 and 0 < ε < 1/2. At ≥ δt dates suppose one of the
following holds, with the same test throughout.

* y_i is odd and y_i belongs to a union of s cosets of one rank r
  subgroup of the positive rationals.
* 2y_i+1 belongs to such a union.

The group and translates may depend on the segment. If s ≤ t^(1/2−ε)
then, uniformly as t grows,

    r ≫_{δ,ε} (log t)² / log log t.

Logs are binary. Rank means dimension over the rationals after
taking all prime valuations. A group can have vastly more supporting
primes than its rank. The argument extends the prime-pool sieve
in [PR 155](https://github.com/AnarchoSystems/Collatz/pull/155)
to dependent prime coordinates. Compare the dense-sample bound of
order (log N)^(3/2)/log log N in
[Prime-power returns and multiplicative complexity, paper 138](https://rstation.ai/problems/collatz/papers/138).
Our clock here is the shortcut clock.

On a least cycle at least half the dates are odd since even steps
halve and odd steps at most double. On an escaping orbit from x
at least t/3 of the first t inputs are odd once t ≥ 3 log x, by
the same estimate. Thus every fixed positive fraction of the odd
states in either setting has the rank bound. Equivalently one can
take the first N odd states on an escape since the time through
the Nth odd input is between N and 2N+log x. For an arbitrary
segment on the odd clock the conversion needs a linear bound on
the total divisions. Long initial strings of even shortcut states
are not controlled by the first test.

## Repeated blocks

Write z_i for y_i or 2y_i+1, respectively. If b is the parity
of y_i then 2z_(i+1) = 3^b z_i + a, with a = b or 1 respectively.
Each selected observation is odd and has a = 1. For selected i < j,

    2^(j−i) z_j = 3^u z_i + C_ij,   0 < C_ij ≤ 3^(j−i) − 2^(j−i).

Here u counts odd steps. The correction starts at zero and at
distance h is updated to 3^b C + 2^h a. In particular any common
divisor divides C_ij. This is the only arithmetic cost per pair.

Assume δ ≤ 1 and r ≤ (log t)², the latter by triviality otherwise.
Take m = floor(c log t) with c = min(ε/8, 10^(−12)δ²).
Partition into disjoint consecutive m-blocks, ignoring the short
remainder. At least δt/(4m) blocks have at least δm/2 selected
cuts for large t. Group these by their m bits of parity, their
m-bit selection mask, and the bin of log Z for the first observation
Z in the block. Use one bin below 1 and successive bins [H,1.01H)
with H = 1.01^j for integers j ≥ 0. Only O(log(t+2)) bins occur
since the range of log Z has length at most t by the step ratios.
This is uniform in the size of the first input.

There is a group with M ≥ t^(1−ε) blocks, since there are at most
O(4^m log(t+2)) groups. Fix it and let I be its set of K selected
offsets. The M starts are distinct so the bin has H ≥ (log t)/3
for large t. Write z_i(Z) for the observation at cut i. Thus

    H−m ≤ log z_i(Z) ≤ 1.01H+m,       K ≥ δm/2.

All observations at a fixed offset are affine functions of Z, with
slope a power of three divided by a power of two.

## Removing shared coordinates

Use all primes p ≥ 5 occurring at selected cuts of this group.
For each start and cut let v_i(Z) have coordinates
ord_p(z_i(Z)) log p. Its ℓ₁ norm is the log of the observation
stripped of its 3-part. At most one cut per start loses more than
2m bits in stripping, by the pairwise correction bound.

At each start assign each prime to a cut maximizing its coordinate,
breaking ties by first occurrence. Split v_i = a_i + e_i into
assigned and discarded coordinates. Across the K cuts the a_i
have disjoint supports. The total discarded mass satisfies

    ∑_{Z,i} ‖e_i(Z)‖₁ ≤ 2 M √(H m³) ≤ MKH/10000.               (1)

Here is the sieve proof. At each p and level l ≥ 1, each cut gives
one residue of Z modulo p^l making its affine form divisible by p^l.
Group cuts with the same residue. For each such class let k count
cuts and n count starts in the residue. With w = log p the left
side of (1) is ∑(k−1)n w. Indeed at each occupied level one copy
is retained, by the maximizing assignment.

A pair of cuts in a class forces p^l to divide C_ij by substitution.
Hence ∑(k−1)² w ≤ 2 ∑_{i<j} log C_ij ≤ m³, using
∑_{0≤i<j<m}(j−i) = (m³−m)/6 and summing corrections over selected
pairs only. At a fixed p,l two different starts occur together in
at most one class and then p^l divides their difference. Therefore

    ∑ n² w ≤ ∑_{Z≠Z'} log |Z−Z'| + ∑_{Z,i} ‖v_i(Z)‖₁ ≤ 4 M² H.

The first sum counts ordered pairs. The diagonal is bounded by the
full mass. Cauchy–Schwarz and the choice of c give (1).

## Sparsifying the right space

Fix one coset label per occurrence. Differences of v vectors with
the same label lie in a single real space of dimension ≤ r. Indeed
the rational valuation differences lie in the group span, then
projection and coordinate scaling are linear. Enlarge this space
by just two vectors

    V = ∑_{Z,i} v_i(Z),         E = ∑_{Z,i} e_i(Z).

By [Reis and Rothvoss, Linear-size ℓ₁ sparsifiers, Theorem 1](https://arxiv.org/pdf/2606.28147#page=3)
there is a nonnegative diagonal D with d = O(r+2) nonzero entries
such that throughout this enlarged space

    ½ ‖v‖₁ ≤ ‖Dv‖₁ ≤ 3/2 ‖v‖₁.

Apply their matrix statement to a basis written as columns with
accuracy 1/2. This external result is the only sparsification input.
The older O((r+2) log(r+2)) row version would lose one log log t.

Individual v_i and e_i need not lie in that space. The two added
vectors suffice because nonnegativity gives exact additivity of
norms on both sums after applying D. Thus

    ∑ ‖Dv_i‖₁ ≤ 2 MKH,       ∑ ‖De_i‖₁ ≤ 2 MKH/10000.

Also ∑ |supp(Da_i)| ≤ Md by disjointness within starts. Call a
cut good for a start when all four conditions hold:

    ‖v_i‖₁ ≥ 0.95 H,        ‖Dv_i‖₁ ≤ 32 H,
    ‖De_i‖₁ ≤ H/64,         |supp(Da_i)| ≤ 16d/K.

At most M pairs fail the first test, and at most MK/16, 0.0128 MK
and MK/16 fail the others respectively. For large t at least M/2
starts have two or more good cuts, since K tends to infinity.

## Two cuts identify a start

For each such start record two good offsets and their coset labels.
At each record the nonzero coordinates of Da_i by their indices in
the d retained rows and their values rounded down in units H/(128d).
Here d ≥ 1 since V is nonzero. Even for enormous starting values,
each integer recorded is ≤ 4096d. The matrix and scale are common
to the group.

Suppose two starts Z,Z' have the same record. At either recorded
cut the rounded vectors have the same code. The sum of rounding
errors per vector is ≤ H/128. As the labels agree, the difference
of the original vectors belongs to the sparsified space. Hence

    ‖v_i(Z) − v_i(Z')‖₁ ≤ 2(2H/64 + 2H/128) < H/10.

The log of the gcd G_i of the stripped observations is half the
sum of their log sizes minus half this distance. Thus log G_i ≥ 0.9H.
Since G_i is prime to six, the common affine slope gives G_i | Z−Z'.
For the two recorded offsets i < j also gcd(G_i,G_j) divides C_ij.
Consequently

    log lcm(G_i,G_j) ≥ 1.8H − 2m > 1.01H.

The difference has absolute value below 2^(1.01H), forcing equality
of the starts. Approximate recovery at a single cut would leave an
uncontrolled residual factor.

Padded lists of at most ceil(16d/K) pairs per cut suffice. Counting
the records gives

    (1−ε) log t − 1 ≤ log(M/2)
      ≤ 2 log s + 2 log m + O((1 + d/K) log(d+2)).

Since 2 log s ≤ (1−2ε) log t, K ≫_δ m and d = O((log t)²), this
proves the rank bound.

## Controls and scope

For actual odd observations the mirror, +5 and +7 multiply the
corrections by −1, 5 and 7 respectively. Absolute values add only
a constant per pair to the log bound. The step ratios are bounded
between 1/2 and 5, so the bin and stripping estimates still hold
with constant adjustments. The shifted recurrence used the exact
+1 identity. This method gives no contradiction without a separate
upper bound on rank. In particular one escaping orbit can keep
introducing new independent prime coordinates.

Finite checks used m = 5,8,11 and starts 2^55 + r + i·2^m for odd
r from 1 through 31 and 0 ≤ i < 12. The tests used all odd cuts
for each of the four translations above including +1, and all cuts
for the +1 shifted observation. There were 236 groups with at least
two cuts. Combining primes with identical valuation columns by
adding their log weights reduced 36064 coordinates to 18660 across
groups. Products verified 83688 assigned-vector distances and
226050 two-cut LCM divisibilities exactly. This is a special exact
compression check. It does not test the general sparsification
theorem or establish an effective threshold.
