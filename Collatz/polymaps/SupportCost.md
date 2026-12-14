# Cumulative payload length with fixed prime support

**Paper theorem.** Follow H≥1 positive odd jumps
2^e y=a x+b with e≥1, choosing from a finite table of positive
odd a and signed odd b. The initial state is x₀. At any subset
of the H source times choose one representation

    D x_i = t_i + u_i,

where D is a fixed positive integer, t_i belongs to a fixed finite
set of signed integers and u_i is a positive integer. Require all
payload ratios to have prime support in the same set of r primes.
Equivalently

    u_i = g Π_(p in S) p^v_(i,p)

with a common positive integer g coprime to every p in S. The
primes, cofactor and exponents can be chosen after seeing the path.

If all sampled payloads have the same binary valuation, then,
writing d=r+1, the **sum over all samples** satisfies

    Σ log₂(2u_i) = O(d log₂(2d) (H+log₂(2x₀))).                (1)

Constants depend only on the jump table, D and allowed tags.
If valuations vary, the same bound holds for the sum of the
**maximum** log₂(2u_i) in each exact class defined below. On a
closed path x_H=x₀ both bounds reduce to O(d log₂(2d) H).
No unit-equation estimate or unproved counting input is needed.

This complements [#122](https://github.com/AnarchoSystems/Collatz/pull/122).
There a finite ratio alphabet allows unrestricted binary valuations
but the starting credit can be quadratic in bit length. Here
even a single ratio may have arbitrarily large prime exponents.
The restriction on repeated exact visits matters even on a closed
path, as the construction below shows.

## Cost along the path

Choose positive integers k,j with a+|b|≤2^k and
D+max|t|≤2^j. Use uncompressed odd-jump indices i=0,…,H.
Let E_i be the sum of division exponents before i, A_i the
product of the preceding multipliers, and define the cost time

    T_i = E_i + (k+2j+3)i,       V=T_H,       W=j+1+floor(log₂ x₀).

Since 2^e y≤2^k x, summing logarithms gives
E_H≤kH+log₂(x₀/x_H), so V=O(H+log₂ x₀).
At samples set n_i=floor(log₂ u_i). We have u_i≤2^j x_i
and x_i≤2^j u_i. Thus

    n_i ≤ W+T_i,        n_l ≤ n_i+(T_l−T_i)     for i<l.        (2)

The second inequality uses x_l≤2^(k(l−i)) x_i. Only an upper
bound on increases is needed. A large decrease is allowed.

Define exact classes by equality of the positive rationals

    2^E_i u_i / A_i.

For i<l put h=l−i, E=E_l−E_i and A=A_l/A_i. The states satisfy
2^E x_l=A x_i+c with |c|≤2^(kh+E), by summing the translations
times later multipliers and distinct earlier powers of two.
Consequently

    Δ = 2^E u_l − A u_i = A t_i + D c − 2^E t_l,
    |Δ| ≤ 3·2^(kh+j+E) < 2^(T_l−T_i).

It vanishes exactly within an exact class. Since A is odd,
two members of one class have ν₂(u_l)=ν₂(u_i)−E. Equal binary
valuations therefore allow all samples. In general keep one
maximum-length representative of each class, breaking ties
arbitrarily. All pairs retained now have Δ≠0 and hence

    log₂ gcd(u_i,u_l) < T_l−T_i.                                (3)

## Summing at relative scales

The following argument avoids summing a reciprocal bound over
all possible absolute bit heights. The number of scales will
depend only on d.

For each retained sample consider d factors, namely g and one
prime power for each prime in S. Their logarithms sum to log₂ u_i.
For a fixed factor position and scale q≥1, list in increasing
time order the retained samples for which the corresponding
factor f_i satisfies

    n_i ≤ q log₂ f_i.

For two successive entries i,l the smaller of f_i,f_l divides
both payloads, since the position is either constant or powers
of one prime. By (3),

    min(n_i,n_l) ≤ q(T_l−T_i).

Together with (2) this gives n_l≤(q+1)(T_l−T_i), whichever
endpoint is smaller. Charging each destination once and using
(2) at the first entry proves

    Σ_(list) n_i ≤ W+(q+1)V.                                    (4)

Using only q=d would already cover every sample, at a cost
quadratic in d. For the sharper bound choose Q the smallest
power of two at least 2d and use q=1,2,4,…,Q. For a sample with
n_i>0 put z_f=min(n_i,log₂ f_i) for each factor. Their sum is
at least n_i. Discarding z_f<n_i/Q loses at most n_i/2.
Each remaining position has a first scale with n_i/q≤z_f,
at which n_i/q≥z_f/2. Hence this sample contributes at least
n_i/4 to the sum of n_i/q over all lists and scales. This also
holds trivially for n_i=0. Summing (4) divided by q gives

    Σ_(retained) n_i ≤ 4d [2W + (3+log₂ Q)V].                    (5)

Add at most 2H to pass from n_i to log₂(2u_i) and use Q<4d.
This proves (1). More precisely, the factor log₂(2d) multiplies
only V in (5), and V≤(2k+2j+3)H+log₂(x₀/x_H). A very large
initial drop can enter this cost, even over one jump.

The method extends the threshold count in
[register classes](REGISTER_CLASSES.md) and the prime-power
return argument discussed there from
[rStation 138, §§2–3](https://rstation.ai/problems/collatz/papers/138).
The [pairwise gcd obstruction](../../obstructions/DyadicGap.md)
shows why logarithmic losses require care in related support
estimates. We make no optimality claim in d.

## Dynamics and computation

* **Closed path.** For a full return, E_H≤kH and
  (2^E_H−A_H)x₀=c with odd A_H. The nonzero integer coefficient
  has magnitude at least one, so x₀≤2^(2kH). Thus both W and V
  are O(H). This also works for an arbitrary choice of a cut
  when defining the exact classes on one lap. Representatives
  need not obey a condition across the cut.
* **Escape.** Along an escaping positive path with fixed starting
  state, a positive density of samples with common binary valuation
  and bounded support size is impossible. Indeed the payloads
  at late samples tend to infinity with the states. Their average
  bit length diverges if there are infinitely many, while (1)
  bounds their sum by O_r(H). The cofactor may vary from one
  finite window to the next but is common within each. Allowing
  a different outside cofactor at every sample would invalidate
  the divisibility step. This argument does not prove that the
  orbit itself escapes or converges.
* **Variable instruction time.** If m retained states are distinct,
  at most |tags|·L^r have payload bit length at most integer L≥1
  by counting possible prime exponents. The outside cofactor is
  fixed. At least half the states have bit length at most twice
  the average, giving total bit length Ω_r(m^(1+1/r)) for r≥1.
  For r=0 there is only one payload. Thus on a closed tagged lap
  with equal binary valuations this many odd jumps are needed
  even for arbitrary updates on the r primes. On open paths the
  same bound applies to H+log₂(2x₀). This concerns the time of a
  particular simulation. No decision complexity lower bound follows.
  The number of stripped twos is E_H and the bit lengths are
  sampled sizes, with neither interpreted as a least period.

## A closed counterexample without the valuation restriction

The difference between all samples and representatives persists
even on closed paths with distinct states before the return.
Use a fixed finite collection of allowed jumps. For m≥2 start
at 2^m+1 and follow (x+1)/2 through

    2^m+1, 2^(m−1)+1, …, 2+1=3.

Sample these m sources with D=1 and tag 1. Their payloads are
2^m,…,2. They form one exact class, and their total log₂(2u)
is m(m+3)/2. To return to the start, construct a reverse path
from y=2^m+1 to 3 by repeatedly taking

    z=4 floor(y/10)+3,      b=2y−5z.

For y≥5, z≡3 modulo four, 3≤z≤4y/5 and b is odd in [−15,3].
All intermediate targets are odd, so iteration reaches 3 after
O(m) steps. Read this path backwards using 2y=5z+b. This closes
the orbit in H=O(m) jumps. The extra states are 3 modulo four,
whereas all states before 3 on the first leg are 1 modulo four.
Both legs are strictly monotone and the lap is simple. The return
to the start is not counted twice. Across the whole return leg the
ratio of the initial payload to the last sampled payload is
2^(m−1), outside any fixed finite alphabet as m varies. The cofactor is 1 and r=1 throughout.

This disproves an unrestricted linear sum for paths with arbitrary
choices from a fixed table. It does not construct one deterministic
residue map realizing the whole family. For open paths even a
single deterministic rule suffices. For b=1,−1,5 the runs

    x_i=3^i 2^(m+1−i)−b,    0≤i≤m,

use exactly one jump of 3x+b per link with one division. With
tag −b and m≥2 the source lengths again sum to order m², while
H+log₂(2x₀) is of order m. See the [translated visits
example](TRANSLATED_VISITS.md#sharpness-and-scope).

With zero tags, ordinary, mirror and +5 odd states have constant
payload valuation for fixed D. The mirror laps through 5 and 17
and the +5 fixed point 5 satisfy the closed bound on repeated
tours. The argument uses no special property of +1. It is a
restriction on encodings shared by the controls.

## Formal scope

[SupportCost.lean](SupportCost.lean) checks the finite list
estimate, a divisor-to-height implication and the arithmetic of
the two legs of the counterexample. Constructing the lists from
orbits, summing over relative scales, closing the reverse path and
the asymptotic deductions are paper arguments.
