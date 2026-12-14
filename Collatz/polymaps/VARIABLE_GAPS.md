# Variable gaps between visits to translated prime registers

**Status.** Paper proof using an external theorem. None of the
deductions here has been checked in Lean. All logs are natural
unless a base is displayed.

## Setting and results

Take a finite table of pairs of integers (a,b), with a positive odd.
Consider a path of positive odd integers with jumps

    2^e z' = a z + b,     e ≥ 1.

Choices can vary. Fix a finite prime set S and finite nonempty set
T of rational shifts. A visit is a state x = s + u with s in T and
u a positive rational supported on S (both numerator and denominator).
Select any subsequence of visits, using a single representation at
each selected time. Gaps h count **odd jumps** between selections.
There is no uniform cap on individual e in the hypotheses. Write

    a_max = max(3, max a),     λ = a_max/2.

* **Unrestricted gaps on escape.** If the odd states tend to infinity,
  the upper density of visits among odd states is at most
  log λ / log a_max. This is about 0.3691 for 3x+1, 3x−1 and 3x+5.
  With shift zero alone the density is zero.
* **Logarithmic gaps.** Fix H ≥ 0 and 0 ≤ c < 1/log λ. Suppose
  every gap from x to y satisfies h ≤ H + c log y. For distinct
  selected integers starting at x₀, the **total** odd jumps from the
  first through the last selection satisfy

      total ≤ log₂ x₀ + O(log log(3x₀)).

  Every infinite selection obeying this gap rule visits an effectively
  bounded set infinitely often. For deterministic maps this forces
  eventual periodicity. The bound also controls cycles below.
  Effectivity assumes given finite data and, for example, rational H,c.

The [bounded-gap argument](https://github.com/AnarchoSystems/Collatz/pull/60)
uses finiteness of solutions to unit equations. The method here uses
a single ratio and allows the number of intervening jumps to vary.
For bounded gaps the earlier count has a stronger O(1)
remainder.
In the [cycle literature comparison](../../obstructions/LITERATURE.md)
the number of local minima enters bounds for a whole lap. Here the
dimension comes from fixed prime support at just two endpoints.
No bound on turns or a closed lap is assumed.

## A link with arbitrary interior

Let z₀=x=s+u, z_h=y=t+v, h≥1. Put m=min z_i including endpoints,
A=∏a_i and E=Σe_i. Call the link exact if

    R = 2^E v / (A u) = 1.

Equivalently the composition F of the actual affine branches
(including the actual division exponents) sends s to t. Indeed
F(x)−F(s)=A·2^(−E)u. This is a rational affine evaluation even
if the shift itself has the wrong parity. In particular A·2^(−E)
must be supported on S. A prime of A outside S, or 2 outside S,
precludes exactness since A is odd.

**Depth bound.** For an inexact link there are effective constants
C,d with

    m ≤ C h (h + log(2x))^d.                                      (1)

Here are details on uniformity. Clear T by a positive common
denominator D, put J=max |Ds|, b_max=max |b| and K=max(1,J,b_max).
One can take D as the product of the reduced denominators, so even
the number and heights of the shifts suffice to bound D and J.
Let P be S together with 2 and all prime divisors of the table's
multipliers. Set q=|P| ≤ |S|+1+Σ_a ω(a), where ω counts distinct
prime factors. With M=a_max+b_max we have

    2^E y ≤ M^h x,      y ≤ M^h x,      A ≤ M^h.

This follows by multiplication of the step bounds since z_i≥1.
The unreduced numerator and denominator of R can be taken as
2^E Dv and A Du. Both are at most (D+J) M^h x. Thus the maximum
absolute prime exponent B of R is at most log₂((D+J) M^h x).

**Cited input.** Use Matveev in the rational form of
[Bordellès, Luca, Moree and Shparlinski, Lemma 2.1, p. 6](https://arxiv.org/pdf/1706.09804#page=6).
For R≠1 use the primes with nonzero exponent as bases. Their
number l is between 1 and q, and their logarithmic heights are log p.
Taking d an integer larger than

    1.4 · 30^(q+3) q^4.5 ∏_{p in P} max(1,log p)

gives |R−1| ≥ exp(−d) B^(−d). In particular d is independent
of h, E and the shifts. For the other constants the bounds above
and below use only the table, D,J and P. The resulting numerical
thresholds can be extremely large.

If m ≤ 6Kh, (1) already holds. Otherwise use the identity

    R = (1−t/y) / (1−s/x) · ∏_{i<h} (1+b_i/(a_i z_i)).

All perturbations have size at most K/m. Applying
|log(1+w)| ≤ 2|w| for |w|≤1/2 gives |log R| ≤ 6Kh/m ≤ 1,
hence |R−1| ≤ 12Kh/m. Combining the bounds proves (1).

## Recovery and exact runs

From the minimum onward each jump satisfies z' ≤ λz + b_max/2.
Summing the geometric series gives

    y ≤ λ^h (m + b_max/(2(λ−1))).

Thus on every inexact link

    log y ≤ h log λ + C₁ log(2 + h + log x).                       (2)

The depth estimate also gives a different conclusion when m ≥ x/3.
Then for sufficiently large x every inexact return needs
h ≥ c₁ x^(1/(d+1)) with c₁>0. Indeed h + log(2x) must be at least
a constant times this power, and the log term is negligible.
For the ordinary map, the absence of a later drop by a factor
greater than three from x suffices for this conclusion.

At a selection write w=ν₂(Du). This is nonnegative since Du is
a positive integer. An exact link reduces w by E since A is odd.
Consequently a consecutive run of exact links starting at z, with
total length L in odd jumps, obeys

    L ≤ Σ E ≤ log₂(Dz+J).

Its final state x satisfies x ≤ M^L z. In particular log x is
O(1+log z). Group each such run (possibly empty) with the next
inexact link of length h to a new selection z'. A final unfinished
run also satisfies the same bound on L. With Z=log z and Z'=log z',
(2) gives the common recurrence

    Z' ≤ h log λ + C₂ log(2 + h + Z),      L ≤ Z/log 2 + C₃.         (3)

## Density with no gap restriction

Select all visits on an escaping path. If infinitely many occur,
there are infinitely many inexact links by the valuation bound.
Number the groups by i≥0. Write Z_i for the log at the start of
group i. For n completed groups let U be the sum of their inexact
lengths h_i and V the sum of Z₁ through Z_n.

For any ε in (0,1), bound C₂ log(2+h+Z) by ε(h+Z)+C_ε.
Summing (3) and using Σ_{i<n} Z_i ≤ Z₀+V gives

    (1−ε)V ≤ (log λ + ε) U + ε Z₀ + C_ε n.

Since Z_i tends to infinity, n=o(V). First take n to infinity,
then ε to zero. This yields n=o(U) and limsup V/U ≤ log λ.
Include the entire next exact run, so the total exact length W
through this point is at most (Z₀+V)/log 2 + C₃(n+1).
The count of visits is at most 1+n+W in 1+U+W observed odd states,
starting with the first visit. The ratio increases with W since
U≥n. During an inexact gap no visit intervenes. This proves the
upper density bound even for prefixes ending inside either kind
of run. With T={0}, take D=1. The odd payload always has w=0,
so W=0 and the density vanishes.

## A bound on elapsed odd jumps

Now impose h ≤ H + c Z' on every link with destination
z', in particular the inexact links of (3). Put δ=1−c log λ>0. Then

    δ Z' ≤ H log λ + C₂ log(2 + H + c Z' + Z).

Bound the log by log(2+H+Z) + log(1+c Z'). The second term times
C₂ is at most δ Z'/2 plus a computable constant (maximize the
difference by differentiation). Thus for an effective K₁≥1

    Z' ≤ K₁ log(2+Z),      h ≤ K₁ log(2+Z)                          (4)

after enlarging K₁. In particular y at an inexact landing grows
at most polynomially in 2+log z. The time bound uses the gap rule
as well as the recovery estimate. At c=1/log λ the left side
vanishes, so this argument gives no upper bound for Z'. No
sharpness of that threshold is claimed.

Choose an effective R₀≥2 such that K₁ log(2+Z) ≤ Z/2 above R₀
and at R₀. By monotonicity [0,R₀] is invariant under the upper
bound in (4). Starting at Z₀, the first exact run costs at most
Z₀/log 2 + C₃ and the first inexact link costs O(log(2+Z₀)).
After that, while Z_i>R₀ the costs L_i+h_i are O(Z_i), and
these Z_i sum to at most 2Z₁ by halving. A terminal exact run
without an inexact successor costs at most the same allowance.
Once inside the interval there are at most floor(exp R₀) distinct
integer group starts and each group costs O(1). This proves the
elapsed bound, including paths consisting only of an exact run.

## Consequences and controls

**Escape and simulation.** Under the logarithmic gap rule an
infinite sequence has infinitely many groups, eventually all
starting at integers ≤ exp R₀. Escape is impossible. In particular
on escape with infinitely many visits the limsup of h/log y is
at least 1/log λ. This applies to finitely many state tags on
products of powers of fixed primes, allowing fixed rational scale
factors by enlarging S. An infinite computation with pairwise
distinct such codes cannot have uniformly sublinear overhead in
the destination bit length. In a finite computation with distinct
codes satisfying the gap rule, the instruction count is at most
the total odd jumps if each instruction uses at least one jump.
There is no general complexity classification of the decision
problem here. Large gaps, variable cofactors and other encodings
remain possible. Total division exponents are a separate quantity,
bounded over N odd jumps by log₂ x₀ + N log₂ M by telescoping.

**Cycles.** For a deterministic map an infinite selection satisfying
the rule forces repetition of a small integer and eventual cycling.
Moreover every cycle allowing such an infinite selection has an
effective bound on its entire odd lap. After the first small group
start all groups have L+h bounded by

    N₀ = ceil(R₀/log 2 + C₃ + K₁ log(2+R₀)).

All intervening odd states are ≤ exp(R₀) M^N₀. A whole cycle is
traversed on this tail, so its odd period is bounded by the same
quantity. A single isolated visit on a cycle does not suffice.
The bound uses the same fixed data across cycles.

**Examples.** For H=1, c=0, T={0} and S={5,7}, the ordinary odd
cycle 1, the mirror odd cycle 5 → 7 → 5 and the +5 odd cycle 5
all allow selection at every jump. Indeed 3·5−1=14, 3·7−1=20
and 3·5+5=20. All these links are inexact at small height.
Nothing here separates the three signs and offsets.

For b=1,−1,5 respectively, take the branch (3x+b)/2 and
shift −b. The family

    x_j = 3^j 2^(k+1−j) − b,      0 ≤ j ≤ k

has k exact jumps of exponent one for sufficiently large k.
All states are positive odd, strictly increasing and in
−b + ⟨2,3⟩. This includes the ordinary example in
[Yang, §7](https://doi.org/10.5281/zenodo.22554650).
It attains the leading coefficient one in elapsed odd jumps.
Thus even density one on arbitrarily long finite segments across
starts is consistent with the upper density bound on a single
escaping path. The example supplies no long cycle.
