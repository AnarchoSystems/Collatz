# Sparse simulation with uniform low-bit agreement

**Paper theorem.** For any integer k ≥ 1 and ε > 0 there is one fixed
positive-integer residue map G of degree at most two with all of the
following properties. Write T for the ordinary shortcut.

* G halves every even input. Among odd inputs the natural density of
  disagreement with T is at most ε.
* G(x) ≡ T(x) modulo 2^k for **every** x. Every starting value has the
  same first k+1 parities under both maps, counting time zero.
* Hitting 1, boundedness and tending to infinity are each PSPACE-complete
  for positive binary starts under polynomial-time many-one reductions.
  Each has a deterministic linear-space algorithm.

The complexity input is the [fixed quadratic paper theorem](FIXED_SPACE.md).
Its last construction changes only a sparse set of odd inputs, leaving
the outside-start upper bound unresolved. Here the route into the code
must also preserve the low output bits. We give all details independently
of other proposed entry rules. No result here is Lean-checked.

## 1. Parameters and the simulation clock

Allow T to halve evens and take (3x+b)/2 on odds. The controls differ
only in the number d of steps around the cycle of 1.

| b | d | Cycle |
|---:|---:|---|
| 1 | 2 | 1 → 2 → 1 |
| −1 | 1 | 1 → 1 |
| 5 | 3 | 1 → 4 → 2 → 1 |

Let F be any fixed map from positive integers to positive integers
with F(1) = 1. Choose s ≥ k+1 with 2^(1−s) ≤ ε/3 and put
D = 2^s, t = s−1. The code C consists of all E(n) = 1+D(n−1),
n ≥ 1. At every code point, regardless of any later selection test, set

    G(E(n)) = 2^(d−1) E(F(n)).

Even steps remain unchanged, so G^d(E(n)) = E(F(n)). This keeps the
entire cycle of 1 unchanged. Moreover T(E(n)) = 2^(d−1)+3·2^t(n−1).
Thus the code rule preserves t low bits.

## 2. Finite parity lifting

Write the parity of x first in a word of successive T parities.
For every m the length-m word identifies x modulo 2^m bijectively.
Indeed adding 2^m preserves the first m parities and changes the
state at step i ≤ m by 2^(m−i) times an odd product of branch
multipliers. This flips bit m, proving the assertion inductively
from the empty word. In particular every finite word occurs on a
positive integer. The converse congruence statement also follows
directly by halving differences at each step with an odd multiplier.

Given an input x, find the unique y in [1,2^(t+s)] satisfying

    y ≡ T(x) mod 2^t,       T^t(y) ≡ 1 mod 2^s.

Concatenate the first t parities of T(x) and the first s parities
of 1. The bijection supplies exactly one such representative, even
if the combined residue is zero. This uses only x mod 2^(t+1).
The ordinary orbit of y is certain to hit C in at most t steps.
We must still make sure that G lets it do so.

## 3. Sparse selection and priority

Choose r ≥ 2 with 2^(1−r) ≤ ε/3, and an integer B ≥ 1 with
(1−2^(−r))^B ≤ ε/3. Put h = 1+rB. At an odd state inspect its
first h **ordinary T** parities. Select if they begin with r ones
or if they contain no run of r ones anywhere.

Among odd residues the first event has probability 2^(1−r). The
second requires all B disjoint blocks of length r after the first
bit to miss the all-ones word. The bijection makes these blocks
independent and uniform. Thus the selected fraction is at most 2ε/3.
From every odd start T reaches selection within h−r shifts. Either
there is no run and the start qualifies, or the start of a visible
run qualifies. This is a deterministic guarantee.

Use the following priority order.

1. On C use the code rule.
2. On evens halve. On any other input for which some T^j(x) belongs
   to C with 1 ≤ j ≤ t, follow T as well.
3. On a remaining selected input output the representative y of §2.
4. Otherwise follow T.

The priority in step 2 is essential. Once the ordinary distance to C
is between one and t it decreases at every step until capture. Thus
a redirection in step 3 reaches C within 1+t steps including that
redirection. From a positive x strip its v₂(x) initial twos. Until
capture or redirection the steps are ordinary. By the first selected
position, either capture or redirection has already occurred, or the
priority rule now guarantees capture within t steps, or redirection
occurs there. Consequently first code time τ satisfies

    τ ≤ v₂(x) + h−r + s.

All changes are confined to selected odd states and C. The latter
costs 2^(1−s) among odds. Every branch agrees with T modulo 2^t.

## 4. A single modulus and the quantitative cost

Suppose F has a polynomial of degree at most two in the quotient on
each residue modulo M. One common modulus for G is

    Q = M·2^a,      a = max(h,t+s).

Indeed the priority test requires at most t+s parity bits, by testing
the length-s word of 1 at each offset through t. The selected test
uses h bits. Redirection is constant on each refined class. On a
code class x = Qj+u, 0 ≤ u < Q, the decoded n increases by Q/D per
unit of j, a multiple of M. Hence its source quotient is affine in
j and the degree bound survives. All remaining branches are affine.
These facts also ensure existence of the stated disagreement density
by comparing two polynomials on each class.

There are real costs to this proximity. For any common **even**
modulus Q with degree at most two, a nonzero disagreement on one
odd class gives disagreement density at least 2/Q among odds.
Indeed the polynomial difference has only finitely many roots there.
On such a class expand the output difference in the quotient j as

    c₀ + c₁ j + c₂ binom(j,2).

Its values at 0,1,2 are multiples of 2^k, so finite differences make
each cᵢ a multiple of 2^k and at least one has magnitude ≥ 2^k.
Thus Q ≥ 2/ε and the coefficient difference in this basis needs
at least k+1 magnitude bits somewhere. In ordinary powers of j the
corresponding lower bound on maximum magnitude is 2^(k−1).
These are representation-specific bounds, not a distance in the
original x variable.

Conversely, for the displayed construction with F fixed the quotient
coefficients of G have magnitude O_F(Q²). Evaluate at j = 0,1,2:
the outside values are O(Q), while the code outputs are
O_F(D(1+Q/D)²) since F has at most quadratic growth. Take finite
differences. For 0 < ε ≤ 1/2, choosing the least allowed parameters
gives s = O(k+log(1/ε)), r = O(log(1/ε)) and
B = O(ε^(−1) log(1/ε)) by (1−u)^B ≤ exp(−uB).
Thus log₂ Q = O_F(k+ε^(−1) log²(1/ε)). No optimality is claimed.

## 5. Precisely how many parities agree?

For 1 ≤ j ≤ t+1 the states at time j agree modulo 2^(t+1−j).
The first step is the output congruence. While a bit remains the
two states have the same parity, so applying T loses one bit and
replacing T by G introduces an error divisible by 2^t. This proves
agreement at times 0 through t.

This uniform horizon is exact. At x = E(2), the first-step difference
is 2^t times an odd integer. Whenever the current difference has
valuation v with 1 ≤ v ≤ t, the next difference has valuation v−1:
the ordinary multiplier is odd, and the new error is divisible by
2^t. Thus the parities at time t+1 differ. More generally, a map
whose entire parity itinerary agrees with T for every start must
equal T. The itineraries from G(x) and T(x) under T then agree
at every finite length, forcing equality by §2. Likewise congruence
at every depth for one fixed map forces exact equality.

## 6. Periods, transients, heights and decisions

Let y be the decoded state at first code entry. From there the states
at offsets di are E(F^i(y)). At offsets di+j with 1 ≤ j < d they are
2^(d−j) E(F^(i+1)(y)). In particular their binary lengths differ from
those of the corresponding source values by at most s+d−1. Distinct
phases have distinct two-adic valuations, including zero on C.

* A source cycle of least period p gives least period dp. Conversely
  every cycle meets C by capture and hence arises this way. An encoded
  start returns to itself exactly at d times its source return times.
* For a source transient μ from an encoded start the new transient is
  zero if μ = 0 and d(μ−1)+1 otherwise. In the last step into the
  source cycle the **first** intermediate state already belongs to
  the expanded cycle. The preceding code state cannot be periodic.
  This also covers d = 1, when the first step goes straight to C.
* For a general start add τ to that formula when μ > 0 for y. If y
  is periodic, subtract from τ the number of immediately preceding
  consecutive phase states 2^j E(y) at times τ−j, for j = 1,2,…,
  stopping at the first mismatch or min(τ,d−1). Those and only
  those earlier points can lie on the cycle before first code entry.

The fixed positive target 1 lies in C. It is hit exactly when F
from y hits 1, including time zero there. Boundedness and tending
to infinity transfer in both directions. For an N-bit arbitrary
start the initial halvings shrink the input. Ordinary steps before
entry add O(1) bits each, and a redirected value has at most t+s+1
bits. Thus decoding requires at most N+O(h+s) bits of state. All
parameters are fixed before the input is given.

Use F from [FIXED_SPACE.md](FIXED_SPACE.md), where F(1) = 1. Decode
after the bounded preliminary computation and use its linear-space
algorithms. For hardness send n to E(n), adding at most s bits.
This gives the three completeness results for each of the three
controls. No lower bound on simulation time follows from hardness,
and there is no pure-return hardness claim. The construction uses
the odd multipliers and the short cycle of 1 shared by these controls.
It gives no reduction to the unchanged classical map.

## 7. Finite checks, separate from the proof

Take F(n) = max(1,n−1), r = 2 and a six-bit window. This uses the
same selection rule with one extra inspected bit beyond two complete
blocks after the initial bit. The delay proof needs only h ≥ r.
For each of the nine parameter pairs below, enumeration over
1 ≤ x ≤ 4096 checked the output congruence, first s actual parities
and first code time. For each coded start with n > 1, recording the
first occurrence of each state through the first repeat gave transient
d(n−2)+1. The entries show maximum odd capture time and a witness.

| b | s = 3 | s = 4 | s = 5 |
|---:|---:|---:|---:|
| 1 | 7 at 165 | 8 at 101 | 9 at 37 |
| −1 | 7 at 27 | 8 at 155 | 9 at 31 |
| 5 | 7 at 37 | 8 at 37 | 9 at 37 |

To reproduce the lift, start with u = T(x) mod 2^t, allowing zero
as an auxiliary state. Compute z = T^t(u) and the number a of odd
steps on the way. Since T^t(u+2^t j) = z+3^a j, take
j = (1−z)·(3^a)^(−1) mod D, then choose the positive representative
of u+2^t j modulo 2^(t+s). Each witness attains h−r+s.
