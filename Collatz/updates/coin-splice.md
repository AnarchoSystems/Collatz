# Replacing initial parities with fair bits while retaining the late orbit

**Paper argument, with [Lean lemmas](../CoinSplice.lean) for the deterministic
step.** T halves even inputs and sends odd x to (3x+1)/2. Write A_t(x)
for its odd count in t steps, λ=log₂ 3 and D=1−λ/2. All logs are binary.

Take a uniform integer x in [X,X+N), X,N positive integers, L=log N.
Let σ(d) be the first shortcut time strictly below x·2^(−d) and σₒ
the corresponding ordinary time (infinite on a miss). For 1≤B≤L,

    Pr{some 0≤d≤L−B has
       |σ(d)−d/D| + |σₒ(d)−3d/(2D)| > C√(LB)} ≪ 2^(−0.0531 B).    (1)

There is **no factor depending on L** on the right. For example,
for any fixed A>0 the fraction missing the deadline at x L^K/N is
O_A(L^(−A)) with K=A/0.0531 and shortcut deadline
L/D+O_A(√(L log L)). Equivalently a fixed large factor F above
the threshold x/N gives error O(F^(−0.0531)) independently of N,
with clock error O(√(L log F)). The obstruction in
[Weaver, paper 191, §6](https://rstation.ai/problems/collatz/papers/191)
gives at least floor(N/F) misses in some translates for any finite
deadline. The optimal power is open.

On [N,2N), putting B=log(Y/2) for 4≤Y≤N gives a strict hit below Y
by shortcut time L/D+O(√(L log Y)) outside O(N Y^(−0.0531)) starts.
Consequently among all positive integers ≤Z at most

    O(Z Y^(−0.0531))                                               (2)

stay ≥Y forever, uniformly for Y≥2. For the octave straddling Y use
the bound with barrier N if N<Y≤2N, then sum geometrically. Smaller
starts have already passed. This includes the basin of any cycle
whose minimum is ≥Y.

**Inputs and comparison.** The rate uses the paper counting result
of [PR 189](https://github.com/AnarchoSystems/Collatz/pull/189)
through [PR 191](https://github.com/AnarchoSystems/Collatz/pull/191).
An alternative rate 0.05002 uses its binomial version. Both use the
signed comparison in [Younso, 14 December 2026, §4.1, (8)](https://hexagonmath.org/pdf/2612.01860v1#page=4).
This recent preprint concerns a fixed floor in its joint passage
theorem. Here we use its local estimate to couple *whole count paths*
in arbitrary translates. Section 5 details the analytic input back
to [Tao, Lemma 7.2 and Proposition 7.3](https://arxiv.org/pdf/1909.03562#page=35).
The paper arguments have not been formally verified. No smooth-start
transfer theorem is required for (2).

## 1. Coupling statement

Write J_t for the sum of t independent fair bits and put

    a_t=3^J_t / 2^t,    W_t=N a_t,    U_t=log W_t,
    S=first t with U_t≤m,

where m is a sufficiently large real parameter ≤L. The walk has
negative drift, S is finite almost surely and m−1<U_S≤m.
Fix 0<ε<1 and A>0. There is a coupling of x, the fair bits, and y
uniform on the integers in a_S [X,X+N) **conditional on the stopped
fair word**, with these properties outside probability O_{ε,A}(m^(−A)):

    |A_k(x)−J_k| ≪_ε U_k^ε                    (0≤k≤S),           (3)
    T^(S+j)(x) = T^j(y),
    A_(S+j)(x) = J_S + A_j(y)                 (all j≥C_ε m^ε).   (4)

Conditional uniformity is before discarding failures. The fair bits
can be dependent on x. In particular (3) does not assert that the
individual parities of x are independent. The state identity in (4)
allows a new estimate on a shorter interval without a loss from the
number of possible passage times.

## 2. One replacement

Use a real half-open interval I of positive reals of length W=2^U
with U large, and an integer z sampled uniformly in it. Put h=ceil(U^ε).
We can sample a fair bit b and z' uniform among integers of (3^b/2) I
given b, coupled so that except with probability O_{ε,P}(U^(−P)),

    T^(1+h)(z)=T^h(z'),   A_(1+h)(z)=b+A_h(z')                   (5)

for any prescribed P>0. Indeed the parity probabilities differ from
fair by O(1/W). On the even branch the image is uniform in I/2.
On the odd branch it is uniform in (3/2)I+1/2 restricted to the class
2 modulo 3. Removing the translation changes bounded expectations
by O(1/W). To remove the residue restriction, use the signed estimate

    |Σ_{w∈I'∩ℤ} p(w) g(A_h(w),T^h(w))| ≪_a |I'| h^(−a),          (6)

with mean-zero period-three mark p of modulus ≤1 and |g|≤1, on
subintervals I' of length 2^h. The leftover interval costs O(2^h).
Take the mark proportional to 3·1_{w≡2}−1 and normalize the two
counts, which differ from their length predictions by O(1).
Choosing a>P/ε gives the required total variation bound on the pair.
Couple the pairs by their common mass and then sample sources in
their fibers. The bounds hold uniformly over all offsets.

## 3. Overlapping the replacements

Start at y₀=x. At step i<S the current source y_i is uniform on the
integers of a_i [X,X+N) conditional on the sampled bits so far.
Use the conditional kernel of §2 given y_i to sample the next bit
and y_(i+1). The bit is fair given the earlier bits by averaging
over y_i. The new source is uniform in the new interval given that
enlarged word. This induction never conditions on past successes.
At S use y=y_S.

The expected number of visits of U_i to any unit interval is O(1).
After the first visit a return j steps later requires an increment
≥−1 in j steps, exponentially unlikely for large j by negative drift
and the binomial tail. Thus all replacements succeed except with
probability O(Σ_{r≥floor m} r^(−P))=O(m^(−A)) for P>A+2.

Fix k. Whenever i+1+h_i≤k with h_i=ceil(U_i^ε), (5) preserves the
state and total count at k between the two descriptions using i and
i+1 sampled bits. Chain these equalities up to the first unfinished
replacement. For k≤S, if the first unfinished index before k is i,
the counts can differ by at most k−i since both remaining strings
have this length. Also

    k−i ≤ h_i ≤ 1+(U_k+k−i)^ε,

since the log width loses at most one per step. Hence k−i≪_ε U_k^ε
by sublinearity. This proves (3). At k=S+j any unfinished i<S would
similarly imply S+j−i≤1+(m+S−i)^ε, impossible for j≥C_ε m^ε.
This proves (4). The Lean theorems splice and track prove the
deterministic chaining and count bounds with arbitrary delays.

## 4. Removing the length loss

First take X≥N. We use the following slightly unrounded form of
[PR 191, §§3–5](https://github.com/AnarchoSystems/Collatz/pull/191).
On an interval of log cardinality l, with parameter b large and
b≤l, except for a fraction

    O(√(lb) 2^(−ρb)),     ρ=0.05312  (or 0.050021),             (7)

there is a date t=l/D+O(√(lb)) with state below the starting
value times 2^(b−l), and |A_j−j/2|=O(√(lb)) for all j≤t.
Indeed the proof ends at the record with residual log width ≤b−1.
Its earlier failures cost O(l³ exp(−2b)) and the source cutoff
costs O(2^(−b/2)). We use (7) only with b≥8 log l, before absorbing
the factor √b in that proof.

Take ε=1/3, A=200000 and m=ceil(2^(B/1000000)). We may assume B
sufficiently large that m>10B and B−3≥8 log(m+2). Bounded B is
covered by the implied constant in (1). When L≤m use (7) directly
with l=L, b=B. Otherwise apply (3)–(4) and write Q=√(LB).
The coupling failure costs O(2^(−0.2 B)). Outside an additional
O(2^(−B)) probability, S≤ceil(10L) and

    max_{j≤S} |J_j−j/2| ≤ 5Q.

For the maximum use the exponential martingale bound
2 exp(−2(5Q)²/ceil(10L)) up to ceil(10L).
For S use the upper binomial tail at ceil(10L), since D>0.2
and B<L/10. Thus S=(L−m)/D+O(Q).

Given the stopped word, the new interval has log cardinality
l=m+O(1). Apply (7) with b=B−3. Its failure probability is
O(√(mB) 2^(−ρB)), which fits (1) even for the alternative exponent,
as √m=O(2^(B/2000000)). This same absorption works when L≤m.
On success t is larger than C_ε m^ε, so by (4)

    T^(S+t)(x)=T^t(y)< y 2^(B−3−l) < x 2^(B−L).

The last step uses y/x ≤ 2a_S and W_S≤2·2^l. The date S+t
is L/D+O(Q). The actual centered counts are O(Q) through this
date by (3), the trivial length bound over the first O(m^ε) steps
after S, and (4) and the terminal count bound thereafter.

Consequently log(T^j(x)/x)=−Dj+O(Q) throughout. The linear part
of the affine identity is at least 2^(−O(Q)) in absolute value
since x≥N. Every suffix multiplier is ≤2^O(Q), so all corrections
together are at most O(L)2^O(Q). The same comparison holds in the
direct L≤m case. Compare the log estimate at each first strict hit
and the preceding date to get the shortcut bound in (1).
The ordinary hit is σ+A_σ because each inserted value exceeds
the preceding input.

For X<N cover [1,2N) by dyadic octaves [2^j,2^(j+1)) with j≤ceil L.
Use B_j=B+j−L in each octave so the entire range of d is unchanged.
Discard B_j<1 at cost O(N2^(−B)). For the others √(j B_j)≪√(LB)
and the exception counts sum geometrically to the asserted bound.

## 5. The signed input

For clarity here is the derivation of (6) following Younso §4.1,
including why the clock and the extra ternary digit are allowed.
Write Y=2^h. Split off i initial halvings, discarding i>h/4 at
cost O(Y 2^(−h/4)+1). The odd input interval has length Y/2^i,
the mark becomes p(2^i u), and the horizon is h−i. Take n=floor(h/20)
odd-to-odd steps. Discard paths using more than 3n shortcut steps
at exponentially small relative cost by fair bits after the initial
odd bit on complete periods of length 2^(3n+1), plus O(2^(3n+1))
points. At fixed time sum s≤3n the test now depends only on the
odd output, since the used count is n.

In reverse order let e_j be the division counts, S_j their partial
sums and F_j=Σ_{k≤j}3^(k−1)2^(−S_k). The odd output is
3^n 2^(−s)u+F_n. For a fixed word, allowable odd outputs form one
class modulo 2·3^n inside this affine interval. Indeed reversing the
steps requires just the final congruence modulo 3^n by successive
division, and the recovered inputs are odd. Removing F_n from the
interval endpoints costs O(1) terms per word as F_n≤3^n. Use the
periodic inverse mark even at the added boundary points.

Now let e_j be independent with probability 2^(−e) at e≥1, and
U an independent uniform trit. On residues modulo M=3^(n+1) write

    P_s(v)=E[1_{S_n=s} p(2^i U) 1_{F_n+3^n 2^(−s) U ≡ v}].

The signed multiplicity of an odd output in the common interval is
3·2^s P_s(v), since each word weighs 2^(−s) and one lift specifies
the initial trit. We need Σ_{s≤3n} ||P_s||₁ ≪_a n^(−a).
Indeed odd outputs traverse all M residues once in each period
of 2M, and the interval length is 3^n 2^(−s)Y/2^i. Partial periods
and earlier boundary errors cost O(2^(3n+1)) per i.

For a primitive character χ modulo 3^(l+1),

    |E χ(F_l) b(S_l)| ≪_R l^(−R)         (|b|≤1, every R>0).

Condition on sums of adjacent pairs and the unpaired last exponent.
The factor b is fixed. Each pair of sum three has two equally likely
orders giving 5 and 7 times 3^(2j−2) 2^(−S_(2j)) at pair j.
The absolute conditional product is therefore bounded by the white
point penalty of Tao §7.1. Use Proposition 7.3 at depth l+1 by
appending one exponent. At most one extra pair is counted, costing
a constant, and the old pair tests are unchanged.

To pass to total variation, stop at the first j with
S_j≥log M−D₀ log n. Fix C₀>a+6 and D₀>3C₀. Discard a missing
crossing, j outside [0.7n,0.9n], overshoot above C₀ log n, or
F_j>n^C₀. The combined cost is O(n^(−a−1)) by exponential
concentration of geometric sums of mean two, a union bound on the
individual exponents and E F_n=n/3. At fixed j,S_j the retained
prefix law on residues F_j has largest atom ≤ n^D₀/M. Indeed
2^S_j F_j<M and this integer determines the word given S_j:
subtract 3^(j−1), read the valuation of the remainder for the last
exponent, divide out that power of two and repeat.

In the Fourier transform on that slice, frequencies divisible by
three vanish by the centered trit mark. For each primitive frequency
the suffix sees a primitive character modulo 3^(n−j+1) after scaling
by 3^j 2^(−S_j). The final trit average and remaining sum indicator
give only a bounded multiplier depending on the suffix sum. Hence
the slice transform is bounded by the prefix transform in absolute
value times O_R(n^(−R)). The sum of squares of the unnormalized
prefix transform is at most n^D₀ by Parseval. Cauchy and Parseval
bound the slice mass norm by O_R(n^(D₀/2−R)). Sum over O(n³)
choices of s,j,S_j with R>D₀/2+a+4 to finish (6).

**Scope.** The coupling uses the classical map. For a translation
coprime to six such as −1 or +5 the inverse offset is multiplied
by that fixed integer, preserving primitive characters, and the
odd image class changes. For the mirror the final log comparison
uses positivity if the correction cancels more than half the linear
term. Thus this argument has no sign discriminator. It bounds
exceptions for both cycle basins and escapes without excluding
either kind of counterexample.
