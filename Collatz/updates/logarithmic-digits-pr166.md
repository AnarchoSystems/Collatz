> Original paper from [PR #166](https://github.com/AnarchoSystems/Collatz/pull/166). See the [edited research note](logarithmic-digits.md) for the previously incorporated results. The additional paper arguments have not been independently certified.

# A logarithmic number of leading digits on distinct Collatz segments

15 December 2026. **Paper proofs.** How many digits can be forced
simultaneously on one actual orbit? This note gives a growing
Benford window and lower bounds on binary runs and signed weights,
without a polynomial ceiling on the states. A companion note
[uses rigidity at polynomial heights](digit-rigidity.md).

Take N distinct successive positive odd states y_i with
2^(v_i) y_(i+1) = 3y_i + b, v_i ≥ 1 and fixed odd b. Write
B_i for their binary lengths, r_i for the number of binary runs,
A = ∑ B_i, R = ∑ r_i. Let D be an upper bound on the irrationality
exponent of λ = log₂ 3. Put

    θ = H₂(1/λ) = 0.9499555…,     c = 1/(D−1+θ),

with H₂ binary entropy in bits. For any fixed 0 < s < c the first
floor(s log₂ N) binary digits across these N odd states have
empirical distribution at total variation distance o(1) from
Benford at that precision. Count too-short numerals separately.
For the first floor(s log₃ N) ternary digits the same holds on N
distinct consecutive **shortcut** inputs (halve even, take
(3y+b)/2 on odd). All limits are uniform in the starting integer.

Consequences for all but o(N) of the odd states, with any fixed
positive tolerance subtracted from the constants:

    r_i / log₂ N                 ≥ c/2,
    binary NAF weight / log₂ N   ≥ c/3,
    balanced ternary weight / log₃ N ≥ 2c/3.

The ternary conclusion here assumes O(N) shortcuts from first to
last odd state. It holds on a fixed escape and on primitive laps.
For b=±1 with B_0=O(N) or on a primitive lap we also obtain

    2A/3 − R ≥ (c/6 − o(1)) N log₂ N.                          (1)

These statements give rates related to the fixed-word results of
[paper 203](https://rstation.ai/problems/collatz/papers/203), the
signed-digit bounds of [paper 272](https://rstation.ai/problems/collatz/papers/272)
and the run polygon of [paper 284](https://rstation.ai/problems/collatz/papers/284).
They concern growth in sample size. A large individual record may
have far more bits than log₂ N.

The linear form exponent 4.116201 of Bondareva, Luchin and Salikhov
as used in [paper 210, §1](https://rstation.ai/problems/collatz/papers/210)
allows D=5.116201 and c>0.19738. Taking the stronger preprint
[Chudnovsky, Theorem 11.1](https://arxiv.org/pdf/2610.28079#page=36)
as input gives D=3 and c>0.33898. Its Lean development has not
been replayed here. The homogeneous two-logarithm linear form
bound of exponent two gives quotient exponent three, since
passing from |qλ−p| to |λ−p/q| costs another q in the denominator.

## A small-state count

On any segment of distinct positive shortcut inputs the count F(Y)
at or below Y is O_b(Y^θ), uniformly in its length. This is the
entropy scale of interval compression, compare the stronger
[Weaver, paper 28](https://rstation.ai/problems/collatz/papers/28).
Here a direct argument suffices. Take k = ceil(log₂ Y) for large Y.
Except for at most k terminal dates, advance each small input by k
steps. At most F(Y/2) land at or below Y/2, by distinctness.
For the others, with a odd steps, the endpoint is at most

    3^a Y/2^k + |b| (3/2)^k.

This follows by affine iteration. Hence a ≥ k/λ − O_b(1).
The corresponding words number O_b(2^(θk)) by the binomial tail
bound. Each determines one class modulo 2^k by the odd multiplier
in the affine identity, so has at most one start up to Y. Iterating
F(Y) ≤ F(Y/2) + O_b(Y^θ) proves the estimate.

The shortcut string through the last odd state of a distinct odd
sample is distinct as well. A repeated even input would force a
repeated next odd input. Thus the estimate also applies on the
odd clock. Dyadic summation gives

    ∑_{sampled y>Y} 1/y = O_b(Y^(θ−1)).                          (2)

## Comparing with a rational rotation

In base r=2 on the odd clock the phase log₂ y modulo one adds λ
and a correction log₂(1+b/(3y)) per step. In base r=3 on the
shortcut clock it adds −1/λ and the analogous base-three correction
only at odd inputs. In both cases the absolute error is O_b(1/y)
on positive transitions. Both rotations have irrationality exponent
at most D by rational inversion.

Choose a>s with a(D−1)+sθ<1. Take the first convergent denominator
Q ≥ N^a of the rotation. The preceding denominator is < N^a,
so Q ≤ N^(a(D−1)+o(1)) by the definition of the exponent and
the convergent error bound. In particular Q=o(N). Partition the
sample into consecutive Q-blocks and a remainder. Drop blocks
meeting inputs ≤ Y=N^s. They and the remainder cost at most

    O_b(Q Y^θ/N + Q/N) = o(1)

of sample mass. Within a surviving block compare phases with the
Q-point uniform grid translated by the first phase and visited in
convergent order. Each phase moves by circular distance at most
1/Q + E, where E is the sum of absolute corrections on internal
steps of that block.

The leading l=floor(s log_r N) digits partition phase space into
at most Y intervals with endpoints log_r j modulo one for
r^(l−1) ≤ j ≤ r^l. Their lengths give the Benford probabilities
log_r(1+1/j). The grid has total variation error O(Y/Q) on this
partition. At most O(Y(1+QE)) grid points can cross a boundary
by the stated movement. Summed over the surviving blocks and
normalized by N, the total error is

    O_b(Y/Q + YQ Y^(θ−1)/N) = o(1)

by (2). The absolute error sum is used once across all blocks.
This proves the two distribution statements. In particular, even
without the compression estimate taking θ=1 and counting distinct
integers directly (a logarithmic loss in the finite harmonic sum)
would give all s<1/D.

## Weights

Under Benford the mass of each l-digit prefix is O_r(r^(−l)).
Thus ordinary binary runs in the prefix are (1/2+o(1))l outside
a vanishing fraction, by counting uniform binary strings (the
adjacent differences are fair independent bits). For signed
representations truncate below the l leading ordinary positions.
The remaining signed integer is the ordinary prefix or that prefix
plus one, since the low tail is strictly smaller than the cut
power in absolute value. Binary nonadjacent form (NAF) uses digits
0,±1 with no adjacent nonzeros. Its length for a given positive
integer exceeds ordinary length by at most one by the geometric
tail bound. The same holds for balanced ternary digits 0,±1.
So l+2 slots suffice in either case.

For binary NAF the count at weight j in m slots is
2^j binom(m−j+1,j), exponentially smaller than 2^m for
j ≤ (1/3−ε)m. Indeed the consecutive count ratio at j to j+1
in the increasing direction is
2(m−2j+1)(m−2j)/((j+1)(m−j+1)), uniformly above one up to
(1/3−ε/2)m for large m. The total is O(2^m) by the recursion
F_m=F_(m−1)+2F_(m−2). For ternary the count is 2^j binom(m,j)
and the usual binomial tail below (2/3−ε)m suffices. These
counts give the weight bounds after taking s up to c.

On a segment spanning O(N) shortcuts, almost-all conclusions on
the shortcut clock pass to the N odd inputs by restriction. The
clock bound holds for B_0=O(N) by telescoping the log heights,
and on cycles by closure. Total variation convergence itself
has only been asserted on the indicated original clocks.

## Subtracting the leading runs from the cap

For b=±1 let L_i be the run count strictly below the first l
binary digits, with zeros allowed as padding at the top of the
low part. Put d_i=(B_i−l)_+. Then

    2L_i + L_(i+1) ≤ 2d_i + O(1).

For d_i>0 take the low d_i bits as an odd integer with a leading
one appended above them. Apply the one-step inequality of
[paper 284, Theorem 1](https://rstation.ai/problems/collatz/papers/284)
to this surrogate. Its run count differs from L_i by at most one.
The low d_i bits of its unhalved product 3z+b agree with the
true product. Deleting trailing zeros changes runs by at most one,
and d_(i+1) ≤ max(0,d_i+2−v_i), so at most two further bits need
be included in the successor tail. When d_i=0 the bound follows
directly from B_(i+1) ≤ B_i+1.

Sum over the N−1 transitions, or around the lap. For the open
case the endpoint cost is O(N) under B_0=O(N), since lengths
increase by at most one. Now ∑d_i=A−Nl+o(Nl), and the leading
portions contribute (1/2+o(1))Nl runs in total. Joining the parts
costs at most one per state. Thus R ≤ 2A/3 − Nl/6 + o(Nl).
Letting s approach c gives (1).

## Limits and checks

The argument permits the mirror and +5 for the leading windows
and signed weights. Small repeated cycles do not satisfy the
distinctness hypothesis for unbounded N. No sign-sensitive
convergence criterion follows from these statistics.

Finite checks used starts 1,3,...,255 and translations −1,1,5,7,
stopping before a repeat or after 128 shortcut inputs. The first
four tested denominator pairs (2,3),(5,8),(12,19),(41,65) for λ
and their negative reciprocal versions gave 48512 grid comparisons
on full blocks within the error bound (floating tolerance 10^(−10)).
For integers below 2^14, 350608 ordinary prefix cuts passed the
signed-weight lower bound using the smaller weight of the two
possible high integers. For odd inputs below 2^14 and b=±1 all
212994 low-part tests satisfied the run inequality with slack
constant six counting unpadded tails. These tests check identities
and estimates, not the limiting theorems.
