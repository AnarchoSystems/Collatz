# An explicit exponent for interval compression in logarithmic time

**Paper proof. The exponent and clock are explicit. The implied
constants and onset are ineffective.** Logs are binary. Use shortcut
Collatz T, halving even inputs and sending odd x to (3x+1)/2.
Write A_j for the number of odd steps before j.

Let I be **any** interval of M ≥ 2 consecutive positive integers,
n the least even integer ≥ log M. Then

* At time t=10000n the number of pairs (T^t(x),A_t(x)) from I
  is O(M^0.947).
* Every single orbit visits O(M^0.947) distinct states in I.
  In particular the sum of x^(−s) over the distinct states of
  any orbit is uniformly bounded for each fixed s>0.947.
* Only O(M^0.947) original starts in I fail to fall below half
  their own initial value by time 3n/2.

No limiting parity law, ergodicity or bound on the interval's
location is assumed. The first claim concerns the size of the image,
not how many original points map to each value.

[Weaver, paper 28, Theorem A and §8](https://rstation.ai/problems/collatz/papers/28)
gives an unspecified exponent below H₂(log₃ 2)=0.949955… at
a squared logarithmic clock, and a shorter clock for the original
halving question. Here we adapt its arithmetic separation and interval
recursion. The conditional copies from
[PR 188](https://github.com/AnarchoSystems/Collatz/pull/188)
allow a numerical entropy calculation. Two changes matter. First,
an early drop of the multiplier already allows recursion, even before
n steps. Second, the cost of imperfect arithmetic decoding is charged
to the excess odd counts at the middle and end of the word.

## 1. Counting the starts that avoid compression

It suffices to work on an interval of length 2^n. Put

    m=n/2,   λ=log 3,   α=1/λ,   τ=1/8000,   θ=H₂(α).

Call a start retained if

    A_j ≥ αj − τn      for every 0 ≤ j ≤ 3m.                      (1)

We show that there are O(2^(0.947n)) retained starts. Partition by
A_m and A_n. If the bound fails we can take a sequence n→∞ and classes
with log size at least 0.947n−o(n), since there are only O(n²) classes.
Sample uniformly from such a class. Use H for Shannon entropy in bits,
B for the binary entropy function, and put

    x=(A_m−αm)/n,     e=(A_n−αn)/n,      x,e ≥ −τ.

Write X,Y for the first two m-bit parity blocks and Z for the state at
time n reduced modulo 2^m. A shared parity step removes one factor of
two from a nonzero difference. Thus XY determines the start in the
interval, and the next m parities determine Z. Define

    s=−B'(α),    G(u)=B(2u(1−u)),    g=−G'(α),
    k_X=(mθ−snx−H(X))/n,    k_Y=(mθ−sn(e−x)−H(Y))/n,
    i=I(X;Y)/n,              d=θ−H(X,Y)/n.

The tangent bound and the chain rule give

    d = s e + k_X + k_Y + i ≤ 0.003 + o(1),
    k_X ≥ 5.76 x²,          k_Y ≥ 5.76(e−x)²,
    H(Z) ≤ mθ + sn(e+τ).                                         (2)

Indeed entropy is at most the sum of the separate bit entropies,
and B''≤−4/ln 2. Thus the loss from the tangent is at least
(2/ln 2) times the sum of squared deviations from α, giving the
stated bounds by Cauchy. The third block has at least αm−(e+τ)n
ones by (1).

## 2. How much ambiguity can remain?

For a word W of length m and a ones let C(W) be the affine correction
in 2^m T^m(u)=3^a u+C(W). Each one at position j (from zero) contributes
2^j times 3 raised to the number of later ones. At fixed a, bit j of
C(W) is bit j of W, possibly complemented according to earlier bits,
by that formula. This gives a triangular injection modulo 2^m.

Take a second draw X' independently conditional on Y and use the same
Y, giving endpoint residue Z'. Put Q=(C(X)−C(X')) mod 2^m. We claim

    H(Q|Z,Z') ≤ λ(x+2τ)n + o(n),
    H(Y|Z,X)  ≤ λ(e+τ)n + o(n).                                  (3)

For X the prefix constraint in (1) gives log max(1,C(X)) at most
m+λ(x+τ)n+O(log n), since the factor 2^j is canceled by at least
αj−τn earlier ones in the full word. For Y the same argument with
positions m+j gives m+λ(e+τ)n+O(log n).

Here are the list bounds behind (3). Vary a chunk W starting at
position l=0 or m, keeping the other chunk fixed within each pair
of rows u,u'. Write V=n−l, r=A_(l+m), b=A_n−r. Then

    2^V (T^n(u)−T^n(u'))/3^b = 3^r (u−u')/2^l + C(W)−C(W').

The two quotients are integers by the common suffix and prefix.
Compare two pairs with equal endpoint differences modulo 2^m. The
fixed chunk may differ between the pairs. For the difference D
of their correction differences we get integers a,c satisfying

    D = 2^(V+m) a − 3^r c,     |c| ≤ 2·2^V.

For every fixed η>0 and all large n, distinct correction differences
are separated by at least 2^(min(m,λr)−ηn). Indeed otherwise D≠0
forces a,c nonzero. Divide this three-term relation by its positive
gcd f to get a primitive zero sum of maximum magnitude L=2^O(n).
No proper nonempty subsum vanishes. Strip 2 and 3 from each entry's
absolute value. The product of what remains is at most

    |a c D|/f ≤ 2L |D|/2^m < 2L · 2^(−ηn).

This contradicts [Evertse, Corollary 1, p. 227](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf),
which gives a lower bound ≫_ε L^(1−ε) for every fixed ε>0. Choose
ε sufficiently small after η. Only differences of starts enter the
height bound, so this is uniform in the offset of I.

For X we have λr=m+λxn≥m−λτn. Packing the differences in the
stated size range proves the first inequality of (3) as η→0.
For Y fix X,Z and compare every possible Y to one reference Y.
All endpoint differences are zero modulo 2^m, and λr=n+λen>m.
Triangularity distinguishes the different corrections. This proves
the second bound.

## 3. Entropy from a conditional copy

For independent bits of parameters u,v the XOR entropy is at least
(G(u)+G(v))/2. Indeed 1−B((1−z)/2) has a power series in z² with
positive coefficients by integrating the logarithm series, valid
at the endpoints by continuity. Apply the arithmetic-geometric
mean inequality termwise to the biases 1−2u and 1−2v.

In the chain rule for Q condition additionally on Y and both earlier
input prefixes. They fix the borrow. By triangularity the output bit
is an XOR up to a known flip. Thus H(Q|Y) is at least the sum over
positions j of the expectations of G(u_j), where u_j is the conditional
one-probability in X given Y and the earlier bits of X.

The function G−3B is convex. Indeed with p=2u(1−u), in the interior,

    G''/B'' = 2(1−2p)/(1−p) + 2p ln((1−p)/p)
            ≤ 2 + 2p(ln(1/p)−1) ≤ 2+2 exp(−2) < 3.

Use its tangent at α and sum. Since the expected sum of u_j is A_m
and the sum of expected B(u_j) is H(X|Y), we obtain

    H(Q|Y) ≥ mG(α) − gnx − 3n(k_X+i).                            (4)

Now H(Y|X,X')≥H(Y)−2ni by conditional independence. Also

    2H(Z) ≥ H(Z,Z')
          ≥ H(Q|Y) − H(Q|Z,Z') + H(Y|X,X') − H(Y|Z,X).

Indeed start with I(Q;Z,Z') and H(Z,Z'|Q), condition the latter
further on X,X' which fix Q, and use the information about Y.

## 4. Numerical contradiction

Combining (2)–(4) yields

    (G(α)−θ)/2 ≤ (λ+g−s)x + (λ+3s)e + 3k_X+k_Y+5i
                   + (3λ+2s)τ + o(1).

Use 5.75(k_X+k_Y+i)=5.75(d−se) and drop the remaining −0.75i.
By the quadratic bounds in (2) the right side is at most

    5.75d + (2λ+g−3.75s)x + (2.75s−λ)(x−e)
      − 2.75·5.76 x² − 4.75·5.76 (x−e)² + 6.31τ + o(1).

The absolute linear coefficients are below 0.38 and 0.545 respectively.
Completing both squares gives an upper bound

    5.75·0.003 + 0.38²/(11·5.76) + 0.545²/(19·5.76)
      + 6.31/8000 + o(1) < 0.02304 + o(1),

whereas the left side exceeds 0.02332. For reproducibility,
λ∈(1.58496,1.58497), θ∈(0.949955,0.949956),
G(α)∈(0.996605,0.996606), s∈(0.77358,0.77359),
g∈(0.10378,0.10379). These intervals can be checked by the
series ln z = 2 Σ_{j≥0} w^(2j+1)/(2j+1), w=(z−1)/(z+1),
with tail from j=100 bounded by 2|w|^201/(201(1−w²)).
This proves the retained count.

## 5. Returning to integer intervals

For each first failure of (1) at j, group by j and a=A_j.
The endpoints are contained in an interval of length at most

    2^n 3^a/2^j + (3/2)^j ≤ 2^((1−λτ)n) + 2^(1.5(λ−1)n).

The additive term follows by iterating the largest possible correction.
For large n, cover each group's endpoints by an interval of 2^l
integers with l the least even integer ≥ (1−λτ)n+2.
Then j+10000l ≤ 10000n since 10000λτ>1.5. Apply strong induction
on even n to the labelled image count. Each of O(n²) groups costs
at most K 2^(0.947l), since the earlier count a is fixed and padding
by deterministic steps cannot increase cardinality. Together these
cost o(K 2^(0.947n)). The retained starts cost O(2^(0.947n)).
Increase K for the finite initial range and the induction closes.

On a single orbit, T^t is injective on the distinct states after
excluding at most the last t transient states before a cycle, so the
same bound holds there. Dyadic summation gives the series assertion.
For the halving claim, starts u>n² that stay ≥u/2 through 3m have
total logarithmic correction O(n/u) by the odd-step factor 1+1/(3y)
at input y. Hence λA_j−j ≥ −1−O(n/u) throughout, which implies
(1) for large n. Smaller starts cost at most n².

**Scope.** The proof works for the mirror and +5 with fixed changes
in correction bounds. An odd translation multiplies C by a fixed odd
integer, preserving triangularity. The count applies to escaping
orbits and primitive cycles but gives neither descent for every start
nor a sign distinction. No numerical onset is claimed.
