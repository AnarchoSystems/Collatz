# A strict counting gap for every ergodic parity law at zero drift

**Paper proof, ineffective.** Logs are binary. Use shortcut Collatz,
halving even inputs and sending odd x to (3x+1)/2. Put λ=log 3,
α=1/λ. Let ν be any stationary ergodic binary process of mean α
and entropy rate h>0. Necessarily h ≤ H₂(α)<1.

There are δ>0 and a fixed neighborhood U₀ of ν specified by finitely
many word frequencies such that for every sufficiently large n, in
**any interval of 2^n consecutive positive integers**, at most

    2^((h−δ)n)                                                    (1)

starts have empirical parity law in U₀ over the first 2n steps.
Use overlapping words, ignoring incomplete ends. The constants may
depend on ν. The elementary count from the first n bits alone gives
exponent h up to arbitrarily small losses.

**Orbit consequence.** Take N consecutive distinct positive inputs,
with N tending to infinity and empirical parity laws tending to ν.
For some κ=κ(ν)>0 only o(N) inputs can be ≤ N^(1/h+κ). This includes
escape prefixes and least laps under the indicated convergence.
Thus the entropy threshold 1/h in
[PR 171](https://github.com/AnarchoSystems/Collatz/pull/171)
cannot be attained by a positive fraction. For an ergodic limit of
unspecified mean, a positive fraction under any polynomial ceiling
already forces mean α. Indeed the segment between the first and last
such dates has length Ω(N) and the same law in the limit by extremality.
Its log displacement is O(log N) and the sum of step correction errors
is O(log N) by distinctness and the harmonic sum.

The method adapts [Weaver, paper 28, §§7.2–7.5](https://rstation.ai/problems/collatz/papers/28).
That work gives a power improvement over the ambient counting
exponent H₂(α), including a uniform compression theorem. Here the
target may be much smaller. We work directly on a hypothetical large
set of starts. Conditional copies replace independent chunks, and
two-bit entropy detects randomness even when every one-bit conditional
probability is 0, 1/2 or 1.

## 1. Saturation

If (1) fails, take n tending to infinity, shrinking the neighborhoods
to ν and the proposed saving to zero. Sample uniformly from the
resulting sets of starts x of size ≥ 2^(hn−o(n)). All length-2n words
in the sample have empirical laws tending uniformly to ν. The same
holds on every subinterval of length ≥ cn for any fixed c>0. Otherwise
pass to limits on the subinterval and its complement. Both limits of
positive weight are stationary by telescoping, so extremality forces
both to be ν. In particular every subinterval of length j has odd
count αj+o(n) uniformly, including short ones by the trivial bound.

Any fixed macroscopic substring W of length l has entropy ≤ hl+o(n).
Indeed for fixed k, condition each bit on just its last k bits and
mix the positions by concavity. The limiting upper rate is bounded
by ν's k-past conditional entropy. Now let k increase.

The first n parities determine x in the interval. Each shared step
removes exactly one binary valuation from a nonzero difference.
Set m=floor(n/4) and write those parities as PXY, with X,Y each
of length m. Let E consist of P and the two odd counts of X,Y.
Then H(E)≤h(n−2m)+o(n) since counts cost O(log n). By the chain
rule and the upper bounds just proved,

    H(X|E,Y)=hm+o(n),    H(Y|E)=hm+o(n),    I(X;Y|E)=o(n).         (2)

Choose p=ceil((1+ε)m) with fixed 0<ε<1/2, to be made small.
Let Z=T^n(x) mod 2^p. Its entropy is at most hp+o(n), since it is
determined by the next p parities.

## 2. Decoding a difference at the endpoint

For a word W of length m let C(W) be the affine correction in
2^m T^m(u)=3^a u+C(W), with a the odd count. Each one at position j
starting from zero contributes 2^j · 3^b with b the number of later
ones. Thus C(W)≤2^(m+o(n)) for either chunk by the interval counts.
At fixed a its residue modulo 2^m is a triangular bijection on the
allowed words onto its image. Indeed it is −3^a times the starting
residue. Equivalently, bit j of C is parity bit j, possibly flipped
according to earlier bits and a, by the contribution formula.

Given E, the following properties hold for all sufficiently large n.

* With X fixed, Z determines Y.
* For two rows having the same Y, the residue Z−Z' modulo 2^p
  determines C(X)−C(X'), even **without** knowing Y. Here the rows
  share E, and when comparing two pairs their common Y may differ.

To see both, vary one chunk W, keeping the other fixed within each
pair. Write s for the start of W, V=n−s, r for the number of ones
through the end of W from date zero, and b for the later odd count.
Subtract the two affine identities and divide by 2^s 3^b. This gives

    2^V (T^n(x)−T^n(x'))/3^b = 3^r (x−x')/2^s + C(W)−C(W').

Both quotients are integers by the shared prefix and suffix. Compare
two such pairs with equal endpoint differences modulo 2^p, using an
identical-row pair for the first property. We obtain

    D = 2^(V+p) A − 3^r B,     |B| ≤ 2·2^V,    |D| ≤ 2^(m+o(n)),

where D is the difference of the two correction differences. The
bound on B uses only the interval length. Thus D=0 by the separation
argument below. For the first property use triangularity as well.

Suppose D≠0. We have λr≥3n/4+o(n)>p and hence neither A nor B
can vanish, since V+p>p as well. Divide the three entries of this relation by their
positive gcd g. The resulting primitive zero sum has no proper
nonempty vanishing subsum and maximum magnitude H=2^O(n).
Strip 2 and 3 from the absolute values of its entries. The product
of the remaining parts is at most

    |A| |B| |D| / g ≤ H · 2 |D| / 2^p,

using H≥2^(V+p)|A|/g. This contradicts
[Evertse, Corollary 1, p. 227](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf),
which gives a lower bound ≫_η H^(1−η) for every fixed η>0.
Take η sufficiently small in terms of ε. This is the two-coordinate
separation of paper 28, (M12), applied directly to differences.

## 3. Why two bits gain entropy

Draw X' independently from the law of X given E,Y, retaining the
same E,Y. Let Z' be its corresponding endpoint. Write

    Q = (C(X)−C(X')) mod 2^m.

We claim that for a constant g₀>0 depending only on ν,

    H(Q|E,Y) ≥ (h+g₀)m + o(n).                                   (3)

Here is a local entropy fact. For laws u,v on integers modulo 4 put
G(u,v)=H(u*reflected(v))−(H(u)+H(v))/2. This is nonnegative by
conditioning on either summand. Equality requires u uniform on a
coset of a subgroup. Indeed equality in both conditioning bounds
makes u invariant under differences of the support of v and vice
versa. The two generated subgroups must coincide and each law is
uniform on its supporting coset. Thus f(u)=min_v G(u,v) is continuous
and strictly positive off the uniform coset laws.

Let U be ν's conditional law of the next two bits given the infinite
past, read low bit first. Let F(U) be the minimum of f over all
permutations of these four atoms obtained by flipping the first bit
and independently flipping the second according to the first, with
each flip optional. Then

    c = E F(U) > 0.

Indeed such permutations preserve the uniform coset laws, which are
point masses, fair pairs with fixed low bit, and the full uniform law.
If the conditional law always had this form, the next-bit randomness
indicator (one for a fair bit, zero for a forced bit given the past)
could never drop from one to zero, since a fair first bit forces a
full uniform pair. Stationarity would make it constant along time
and ergodicity would force h=0 or 1.

For position j=0,...,m−2 let U_j be the conditional law of the pair
of X bits given E,Y and the preceding X bits. Then

    (1/m) Σ_j E F(U_j) → c.                                       (4)

For detail, mix j uniformly, ignoring the first k positions for fixed
k. The pair law given just the last k bits converges in distribution
to the corresponding ν conditional law by empirical convergence.
Its mean entropy tends to H_ν(next pair | k past bits). With full
conditioning including j the mean pair entropy tends to 2h by (2)
and the chain rule, since each interior bit occurs twice. The
difference is the expected relative entropy between the fine and
coarse conditional laws. It tends to zero in the iterated limit
n then k by martingale convergence. Pinsker's inequality and uniform
continuity give (4), again using martingale convergence for F.

Decompose Q from the low end into two-bit blocks, allowing singleton
ends. In the entropy chain rule condition further on both earlier
input prefixes. They fix the borrow. The next output pair modulo 4
is a translated difference of independent pairs, each transformed
by a triangular permutation as above. Its entropy is at least the
average of their entropies plus F(U_j). Singleton bits give the
average bound alone. Summing recovers H(X|E,Y) plus the bonuses.
Average the partitions beginning at positions zero and one so each
possible pair contributes half its bonus. This proves (3) with
g₀=c/2.

## 4. Fitting the information into the endpoint

Given E, the pair Z,Z' determines Q by §2. Given also X,X', it
recovers Y. Thus

    2H(Z) ≥ H(Z,Z'|E)
          ≥ H(Q|E,Y) + H(Y|E,X,X').

Indeed in the second chain rule term one can condition further on
X,X', at which point Q is redundant. Conditional independence gives
I(Y;X,X'|E) ≤ 2 I(Y;X|E). Hence the right side is at least
(2h+g₀)m+o(n), impossible for 2hε<g₀. This proves (1).

For the orbit consequence take n=ceil((1/h+κ)log N) with
(h−δ)(1/h+κ)<1, shrinking δ if necessary. All but o(N) dates
have their next 2n bits in U₀. Indeed the average of these empirical
laws tends to ν by shifting, ignoring boundary dates. Any limiting
distribution of the laws is supported on stationary measures with
barycenter ν, hence concentrated at ν by ergodicity. Now apply (1)
and distinctness.

**Scope.** The proof survives for fixed odd translations such as
−1 and +5. The correction gets a fixed odd factor, preserving the
triangular property and costing O(1) extra bits. There is no sign
test. No control of a single exceptional start follows, and a
hypothetical escape need not spend a positive fraction of its time
below any polynomial ceiling.
