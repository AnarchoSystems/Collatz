# Recovering reverse Collatz steps at the critical Bernoulli parameter

**Paper proof.** How much ternary precision is needed to distinguish
a path from its legal competitors? For independent letters, even at
zero log drift, we get a summable error and bounded total information
loss. This also supplies a control for the integer test of
[PR 216](https://github.com/AnarchoSystems/Collatz/pull/216).

## 1. Statements

Logs are binary. Use independent reverse letters E(Y)=2Y and
O(Y)=(2Y−1)/3 with odd probability p, where

    α = 1/log 3 ≤ p < 1.

Let C_a be the root residue modulo 3^a making the path through
the a-th O legal. Clearing denominators and reducing gives one
such residue and all shorter constraints. These nested classes
define a random ternary root with law μ_p. Write W_a for the
stopped word and B for the first letter. Then, for c,C>0
depending on p,

    H(B | C_a) ≤ C exp(−c log²(a+1)),                             (1)
    H(W_a | C_a) = (1/p) sum_{j=1}^a H(B | C_j) = O(1).          (2)

Here H is Shannon entropy in bits. In particular

    H(C_a) = a H₂(p)/p − K_p + O(exp(−c' log²(a+1)))

with a finite limiting loss K_p. The geometric gaps are independent
with mean 1/p, so the rate and qualitative infinite recovery are
covered by [ternary entropy](ternary-entropy.md). We address the
finite error. See also [Weaver 150](https://rstation.ai/problems/collatz/papers/150/v1)
on inverse memory with different source constraints.

Now draw **forward** parity bits independently with parameter p.
For the first t bits, reverse them, count their a odd letters, and
let C be the resulting class modulo 3^a. Put

    L_t(q) = μ_q(C) / (q^a (1−q)^(t−a)),           p ≤ q < 1.

Then L_t(q) increases weakly to a finite limit almost surely.
Its limiting log has all finite moments. In particular the
statistic L_t(3/4) of PR 216 stays bounded even at p=α, where
the log gain oscillates without bound in both directions. The
same boundedness holds on any forward law whose prefix probabilities
are at most a fixed polynomial in t times those at p. This includes
conditioning a length-N critical walk to stay positive, uniformly
in N up to its horizon in the moment bound (see §6).

## 2. Two possible histories

Sample C_a and then two conditionally independent histories given
it. Each marginal is the original independent process. It suffices
to bound the probability of distinct first letters by the right
side of (1). Indeed given posterior odd probability u, the error
of guessing the more likely bit is min(u,1−u) ≤ 2u(1−u), the
disagreement probability. Apply concavity of binary entropy and
decrease c.

Fix n≤a large. Call an arm good at n if all its first j≤n
odd counts b_j satisfy

    |b_j−pj| ≤ R = ε sqrt(n log n),

where ε>0 will be sufficiently small. We prove that disagreement
with both arms good costs at most exp(−c_ε sqrt(n log n)).
The estimate uses only marginal probabilities. The difficulty at
criticality is that the real inverse correction can cost
exponentially many choices in R.

Apply the j reverse letters formally to the real number zero,
obtaining z_j in 3^(−b_j) Z. The endpoint from a common ternary
representative Y of C_a is z_j + 2^j Y/3^b_j. Also

    |z_j| ≤ n 3^(2R)

on a good arm, since each suffix of length l has at least pl−2R
odd letters and 2^l ≤ 3^(pl). Each additive term is −1/3 times
such a suffix multiplier. At n orient the arms by smaller count
first. With h=b_n(second)−b_n(first) in [0,2R], their formal
endpoints satisfy

    z_n(first) = 3^h z_n(second) + Δ,             Δ integral.

Indeed the Y terms cancel, so the difference belongs to Z₃ as
well as Z[1/3]. There are at most exp(C₀ R) choices of h and Δ
for large n, with C₀ independent of ε. The same cancellation
applies at all shorter cuts when counts agree.

## 3. Forward comparison

For each fixed orientation, h and Δ read the first arm's n
letters backwards as forward parity bits. Under its marginal
these are fresh independent Bernoulli(p) bits. Realize them at
U in Z₂ with independently continued bits. Set V=3^(−h)(U−Δ).
The first n parities of V must reproduce the second arm in
forward order. Indeed the formal endpoints are binary integers
in the 2-adic sense and have the indicated parities. Prescribing
n parities fixes exactly a residue modulo 2^n since both inverse
branches scale by twice a binary unit. Replacing the first formal
endpoint by U therefore preserves both words.

Write d for the remaining second count minus first count,
initially h. At each step the second state is affine in the
first with slope 3^(−d) and past-known intercept. Whether the
bits differ is predictable since this slope is an odd unit.
At a mixed step d rises with probability p>1/2 and falls otherwise.
It must end at zero. Thus having at least M mixed steps and
ending at zero costs O(exp(−c_p M)) by the biased walk bound
summed over move counts. The bits used on mixed steps can be
drawn from a separate independent stream.

Set

    M = δ sqrt(n log n)

for small fixed δ. Consider fewer than M mixed steps. A matching
run beginning at d≠0 and lasting l steps specifies the current
first state modulo 2^max(0,l−O(log n)), by equality of the two
residues modulo 2^l and v₂(3^|d|−1) ≤ 2+log n for 0<|d|≤n.
The valuation bound follows by factoring differences of squares.
Thus its conditional probability is at most
p^max(0,l−O(log n)), by the parity bijection. Prescribe the
mixed positions in exp(O(M log n)) ways. For each prescription
the runs and their lengths are fixed, and d is known at each
start. Multiplying the conditional bounds shows that a total
of ≥n/4 matching steps at nonzero d costs exp(−Ω(n)) even
after the union. Formally one may weight each successful run
by the reciprocal of its conditional upper bound and iterate
conditional expectations.

The remaining matches occur at d=0. There the difference of the
states equals the difference of the two formal endpoints for the
remaining reverse prefixes, since their slopes agree. Hence it
is an integer of magnitude ≤2n 3^(2R). It cannot vanish before
the end, since then the remaining forward bits agree, including
the final bit where disagreement was required. Thus each such
run has length at most C₁ R with C₁ absolute for large n.
This bound alone would only force order n/R mixed steps, which
does not pay for the initial choices.

## 4. A long match reveals its odd count

Call a maximal matching run at d=0 long if its length l is at
least n^(1/3). Short ones account for ≤(M+1)n^(1/3)=o(n) bits.
At least n/2 bits must therefore be in long runs.

At the start of such a run the exact length l is already known.
It is the binary valuation of the current nonzero difference.
If that difference is 2^l D with D odd, at the end it is

    3^b D,

where b is the number of odd bits in the run. Conditional on the
past, b is binomial(l,p). Put k=ceil(log n)+3. For distinct b
between zero and l the values 3^b D are distinct modulo 2^k by
the same valuation bound. Fix the next k first-arm bits after
the run. They are independent of b and determine the first
state there modulo 2^k. Thus the possible b give **distinct**
next k second-arm parity strings.

Choose γ>0 with H₂(γ)<1/12 and γ<1/2. The chance of at most
γk mixed steps among those next k positions is at most

    2^(k H₂(γ)) max_b Pr(Binomial(l,p)=b) ≤ n^(−1/13)

for large n, by the Hamming ball bound and the O_p(l^(−1/2))
maximal binomial mass. This is conditional on the run start,
without conditioning on goodness or the terminal comparison.

To use disjoint tests, take the first long run with room for
its k following bits, read through those bits, then take the
next long run whose start has not been passed, and repeat.
Starts are recognized predictably by d and the valuation, with
a preceding mismatch or the initial boundary. Only one further
long run can start inside each k-bit test and at most one is
lost at the end. On a successful comparison there are at least

    J = floor(n/(5 C₁ R))

selected tests for large n. For the first J, at most M/(γk)
can have more than γk mismatches. Choose constants so this
is ≤J/2. At least half the tests must then have the small
conditional probability above. Their joint cost is at most

    2^J n^(−J/26),

by iterated conditioning, counting a missing required test as
failure. This argument uses the marginal independent bits and
does not assume independence between the two histories.

For clarity, fix δ small and then ε sufficiently small. The
mixed-step tail exp(−c_p M) beats exp(C₀ R), the test count
condition holds since M/(kJ)=O(δε), and J log n is of order
sqrt(n log n)/ε. Thus all three costs survive the union over
initial choices. This proves the claimed good-scale estimate.

## 5. Finding a common good scale

Use all n=2^j between sqrt(a) and a. If there is no jointly
good scale, one marginal fails at Ω(log a) scales. In that
marginal partition the letters up to the largest scale into
the first letter and blocks (2^(i−1),2^i]. Write X_i for the
largest absolute centered partial sum starting at the beginning
of block i divided by 2^(i/2), including X_0 for the first bit.
These independent variables have uniformly subgaussian tails by
the maximal Hoeffding bound. The normalized maximal deviation
through 2^j is at most

    sum_{i≤j} 2^((i−j)/2) X_i.

Failure at the stated number of scales forces the sum over j
of these maxima to exceed c ε (log a)^(3/2), hence the sum of
the X_i exceeds a constant times that threshold. By Cauchy
the sum of their squares is then Ω_ε(log² a). A small positive
exponential moment of each square is uniformly bounded, giving
probability exp(−Ω_ε(log² a)). A union bound over the good-scale
estimates from §4 now proves (1).

Given the first letter and C_a, the remaining word has the
original law conditioned on the transformed class. An E
multiplies the root by two, retaining a digits, and an O
uses (2Y−1)/3, retaining a−1. Averaging over the first letter
thus gives for F_a=H(W_a | C_a)

    F_a = H(B | C_a) + (1−p) F_a + p F_(a−1).

The entropies are finite by the geometric coding and F_0=0.
This gives (2) and the stated entropy expansion by the chain
rule since C_a is determined by W_a.

In operational terms, for a>b≥1 one can recover W_(a−b) from
C_a with error at most C exp(−c log²(b+1)), uniformly in a.
Guess the most likely next letter given the current residue
and precision, updating after each guess. Bound the first mistake
by the expected number of incorrect one-step predictions along
the true path. At remaining precision j>b there are on average
1/p opportunities. More explicitly, on entering that precision
the unused letters have their original independent law, and
after l initial E letters the same holds with weight (1−p)^l.
The resulting bound is the tail of (2) since binary error is
at most binary entropy. An infinite loop of guesses counts as
failure and requires an earlier wrong prediction almost surely.

## 6. The forward statistic

A forward extension prepends one reverse letter. For q=p the
increment of log L is exactly the surprise

    −log Pr_p(first reverse letter | C_a)

at the new class and observed bit. Indeed the remaining class
is the preceding forward class under the transformation of §5.
This identity also holds for any parameter q using its own law.
For a=0 the class is unrestricted. In particular increments are
nonnegative, and log L_t(p) ≤ t log(1/(1−p)).

Under independent forward bits, reversing the length-t prefix
gives independent reverse bits. For each fixed a≥pt/2 the
expectation of this nonnegative surprise restricted to exactly
a odd bits is at most H(B | C_a), simply by dropping the
restriction in an infinite reverse sample. Smaller counts cost
exponentially little by the linear bound and a binomial tail.
Thus the expected increment is O(exp(−c log²(t+1))) with
adjusted constants. The linear bound gives summability even of
the L^m norms of increments for every fixed m≥1. This remains
true with polynomial prefix domination. For a finite horizon
use the same domination only through that horizon. At criticality
the centered walk with steps log 3 times the bit minus one has
positive survival probability of order (N+1)^(−1/2) through N,
and from height u≥0 an upper bound C(1+u)/sqrt(N+1) by the
standard ballot estimates (as used in
[PR 213](https://github.com/AnarchoSystems/Collatz/pull/213)).
The ratio for a length-t prefix under survival conditioning is
therefore O((1+t) sqrt((N+1)/(N−t+1))) = O((1+t)^(3/2)).

Finally set β=log(1−q)/log(1−p) ≥1. For a fixed class C sum
over compatible words stopped at the a-th O. Dividing by the
observed length-t word probability gives

    L_t(q) = sum (1−q)^(j−t) ≤ L_t(p)^β,

where j is each stopped length. This includes a=0 via the empty
word. Monotonicity and the log moment conclusions follow.

## 7. Scope

For the mirror and the +5 map the root classes are multiplied
by the respective odd intercept, a ternary unit in both cases.
The entire probability result is unchanged. The proof uses
neither positivity nor eventual periodicity of any integer.
Independent critical bits have zero probability of coding a
positive integer, and a single such integer does not satisfy the
polynomial domination assumption. Thus even almost sure boundedness
under critical tilting cannot decide the integer alternative of
PR 216. A proof by forcing growth has to use more than the
real drift and typical finite-window decoding.
