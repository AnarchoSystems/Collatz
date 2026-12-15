# Ordinary integer traces of the Syracuse law and an escape criterion

**Paper proof using Tao's white-point estimate.** At every fixed
positive odd integer the normalized ternary atoms converge with
finite total variation in depth. The statement extends to the
joint real law in bounded Lipschitz distance. A moving integer
can behave differently. The maximum absolute one-step change
divided by the integer has a limit, positive exactly if there
is a divergent Collatz orbit.

The motivation is the integer restriction left by
[PR 217](https://github.com/AnarchoSystems/Collatz/pull/217).
Here the reverse division counts have their original fair-bit
law. We use genuine positive integer preimages to sum signed
errors over **all** hitting depths.

For comparison, Valbuena's [canonical trace](https://doi.org/10.5281/zenodo.23025885)
identifies the integer Cesàro limit, as described in
[Weaver §8](https://rstation.ai/problems/collatz/papers/12).
The [joint affine law §9.2](https://rstation.ai/r/collatz/posts/33)
uses Cesàro normalization for real fibres. We address individual
depths. Neither identification is needed for the convergence
argument below. No priority claim.

## 1. Statement

Take independent positive e_i with probabilities 2^(−e_i), put
S_i=e₁+...+e_i, and use the same series in two completions:

    R = sum_{i≥1} 3^(i−1) 2^(−S_i) in the reals,
    Z = the corresponding sum in Z₃.

Both converge almost surely since E e_i=2>log₂ 3. For positive
odd y write

    ρ_n(y) = 3^n Pr(Z ≡ y mod 3^n),
    ν_{n,y} = (3^n/y) Law(R/y ; Z ≡ y mod 3^n),

where the law is restricted without renormalizing. Thus ρ₀=1.
Use the bounded Lipschitz norm testing against functions bounded
by one with Lipschitz constant at most one.

1. For each y, ∑_{n≥0} ‖ν_{n+1,y}−ν_{n,y}‖_BL is finite.
   In particular ρ_n(y) converges absolutely in differences.
   Whenever the limiting mass is positive, the ordinary conditional
   real laws converge weakly, to the same limit as the mass-weighted
   Cesàro laws.
2. Define

       M_n = max_{y positive odd} |ρ_{n+1}(y)−ρ_n(y)| / y.

   It suffices to take y<2·3^(n+1) by periodicity of the numerator.
   The limit of M_n exists. It is zero iff every positive integer
   orbit is eventually periodic. This does not exclude other cycles.

## 2. Transport of a centered trit

Write T for the shortcut map and U for the odd Syracuse map.
For odd W put

    g_n(W) = 3^n / 2^(sum of the first n division counts from W),
    p(W) = ρ₁(W)−1 = −1, 0, 1 for W ≡ 0, 1, 2 mod 3.

The formula for p follows by summing even or odd exponents.
For fixed y, the words of n exponents legal at y correspond
exactly to positive odd W with U^n W=y. Indeed invert by
Y ↦ (2^e Y−1)/3. The final congruence implies all earlier ones
by reduction, and integral inverses stay odd and positive. The
word weight after multiplying by 3^n is g_n(W). Hence

    ρ_n(y) = sum_{U^n W=y} g_n(W),
    (ρ_{n+1}(y)−ρ_n(y))/y = sum_{U^n W=y} p(W) g_n(W)/y.        (1)

The last identity extends the path by one inverse letter at W.
We have g_n(W)/y ≤ 1/W. For a fixed n all sums converge
absolutely by comparison with the unrestricted word sum 3^n.

Set b_y=1 unless y is periodic for U. In that case put
b_y=1−λ_y where λ_y is the gain of one least lap. It lies
strictly between zero and one since the affine correction is
positive. For any W the visits to y are unique or repeat with
geometrically decreasing weights, so

    b_y sum_{n: U^n W=y} g_n(W)/y ≤ 1/W.                         (2)

The crucial estimate for X=2^m, m≥2, any B>0, is

    b_y sum_n | sum_{X≤W<2X, U^n W=y}
             p(W) (g_n(W)/y) f_n(1−W g_n(W)/y) | ≪_B m^(−B),   (3)

uniformly in y and bounded Lipschitz tests f_n as above. All W
are odd. At a **single** n the same bound holds without b_y.
The dependence on n in these tests will let us sum norms.

## 3. Proof of the shell estimate

We use the centered trit consequence of
[PR 192 §5](https://github.com/AnarchoSystems/Collatz/pull/192)
and the fixed modulus case of
[odd progression clocks](odd-progression-clocks.md). An argument
from the published Fourier input is included in §7. On an interval
I of length 2^h, for any bounded test of the endpoint and odd
count A_h during h shortcut steps,

    |sum_{W odd in I} p(W) G(T^h W,A_h(W))|
       ≪_B 2^h h^(−B) ‖G‖∞.                                    (4)

Take h=floor(m/2) and partition the shell into such intervals.
Choose arbitrary signs σ_n on a finite set of depths, zero
elsewhere. We bound the signed sum corresponding to (3). At a
single depth take just that sign and replace b_y by one.

Discard W visiting y in the first h shortcut steps including
time zero, at cost O(2^h/X) by (2) and the at most two inverse
choices per step. Put z=T^h W, a=A_h(W) and l=3^a/2^h.
For the remaining W, every visit in the sum occurs at or after
h. Along the first h steps every state is ≥X/2^h. Thus

    W l/z = product_{odd inputs u before h} 3u/(3u+1)
          = 1 + O(h 2^h/X).

For each shortcut visit T^j z=y let r=A_j(z), d=3^r/2^j.
The corresponding depth and gain are n=a+r and g_n=l d.
In the test argument replace W l d/y by z d/y. The total
cost over the shell is O(h 2^h/X) by (2) and z d/y≤1.
The resulting summand apart from p(W) is

    G(z,a) = b_y sum_{j: T^j z=y} σ_{a+r} (l d/y) f_{a+r}(1−z d/y).

On realizable pairs this is bounded by l/z ≤1/X, even for
discarded W, using the same geometric series on visits from z.
Extend by zero elsewhere. For a single depth there is at most
one j since y is odd, so no b_y is needed. Restore the discarded
inputs in this transformed sum at cost O(2^h/X). Now (4) on
each interval proves (3) by taking the signs of the inner sums.
This use of the clock is important. Paying an error separately
for every possible first arrival time would give no summable
estimate for a very late arrival.

## 4. Real coordinate and ordinary convergence

First truncate R after n terms. Its value for the word from W
is y−g_n(W)W. Write P_n for the measure with this truncation
in place of R in ν_{n,y}. In extending one inverse step from W,
the normalized real location increases by g_n(W) 2^(−e)/y,
at most 1/W. The total new weight over W is
ρ₁(W) g_n(W)/y. Thus testing P_{n+1}−P_n gives the sum of (3)
over shells, with the finitely many small W included, plus
an error at most

    2 sum_{U^n W=y} (g_n(W)/y) / W.

These errors sum to O(1/b_y) by (2). Apply (3) with B=2 and
independently chosen near-maximizing tests at each n. Small
inputs cost O(1/b_y) directly. Hence the truncated laws have
summable differences and converge weakly by compact support
in [0,1] and bounded mass.

The omitted real part divided by y has law g_n(W) R'/y for a
fresh copy R'. For any fixed 0<q<1, E(R')^q is finite by
subadditivity and E[(3·2^(−e))^q] < 1 (the multiplier has mean
one and is nonconstant, with the power taken before expectation).
The BL error is therefore at most

    C_q sum_{U^n W=y} (g_n(W)/y) W^(−q).

Again (2) makes this summable in n. This proves the first claim,
in fact with total variation in the BL metric O(1/b_y).

## 5. The moving maximum

Use (1) and the single-depth form of (3). Uniformly in n and y,
restricting (1) to W<2^m costs O_B(m^(−B)) for every B by summing
the shells with a larger exponent. For fixed cutoff we have
only finitely many forward orbits. Their partition by equality
of U^n W eventually stabilizes, since it can only coarsen.
Also g_n(W)/U^n W decreases to a limit. Thus the supremum of
the absolute truncated sum over y has a limit, being eventually
the maximum over a fixed finite partition. Uniform approximation
proves existence of lim M_n. If every orbit repeats, each
individual weight tends to zero by the lap contraction, and
so does lim M_n.

Conversely, let x be an escaping odd start and y_j=U^j x.
These targets are nonperiodic. We have

    g_j(x)/y_j ≥ c_x > 0

because the product of 3u/(3u+1) over distinct odd inputs stays
positive by [logarithmic digits](logarithmic-digits.md), and
the initial factor is 1/x. Hence ρ_j(y_j)/y_j ≥ c_x.
Telescope (1) from depth zero through j−1 at this one target.
The initial 1/y_j tends to zero. By (3) with b_{y_j}=1, all
W≥2^m together contribute at most c_x/4 in absolute value
**summed over those depths**, for m fixed sufficiently large.

Each smaller W can contribute at most once to the telescope.
Moreover if it ever meets the x ray, its hitting depth at y_j
for large j equals j plus a fixed integer, by determinism and
nonrepetition. Thus the small-source contributions are confined
to the final K depths of the telescope for some fixed K≥1.
The sum of the full increments in these K positions is at
least c_x/2 for large j, since all earlier increments come
from the large-source tail. Therefore lim M_n ≥ c_x/(2K).
This argument avoids assuming any sign for the centered marks
or any quantitative onset of predecessor density.

## 6. Controls and limits of the test

An exact finite calculation gives the following initial maxima.
For each residue use ρ₀=1 and sum 3·2^(−e) times the previous
value at (2^e y−1)/3 over integral branches. At step n to n+1
use e=1,...,2·3^n and divide by 1−2^(−2·3^n) by periodicity.

| n | maximizing odd y | M_n rounded |
|---|---:|---:|
| 0 | 3 | 0.3333333333 |
| 1 | 5 | 0.2857142857 |
| 2 | 1 | 0.1507879287 |
| 3 | 5 | 0.0929141030 |
| 4 | 13 | 0.0862902286 |
| 5 | 5 | 0.0955567009 |

The maximum need not decrease. No estimate forcing its limit to
zero is supplied. In particular compactness at each fixed y does
not give uniform decay. Nontrivial positive cycles also contract,
and are invisible to this escape test.

For the mirror the ternary law reflects by negation and (4)
survives. But at the mirror fixed point 1 the one-letter inverse
loop already gives mass ≥(3/2)^n in the corresponding normalized
atoms. The product bound and summation over visits genuinely use
the positive intercept. With +5, integral inverse steps need not
stay positive (v=1 at y=1 gives −1), so the genuine positive
preimage identity fails.

## 7. The fixed trit input

Here are details to specify exactly which mixing is used in
(4). The argument follows PR 192 §5, using
[Tao §7.1, Lemma 7.2 and Proposition 7.3](https://arxiv.org/pdf/1909.03562#page=35).
We only need odd inputs and a single centered trit.

Use k=floor(h/20) odd transitions and let F_j denote the first
j terms of R. For any primitive character χ modulo 3^(l+1),

    |E χ(F_l) b(S_l)| ≪_A l^(−A),              |b|≤1.             (5)

Indeed condition on adjacent pair sums and any unpaired last
exponent. The multiplier is fixed. At pair i of sum three
the two orders give factors 5 and 7 times 3^(2i−2) 2^(−S_(2i)).
The absolute conditional product is thus bounded by Tao's
white-point penalty on pairs of sum three. Apply his estimate
at depth l+1 with one extra independent exponent. The old pair
tests are unchanged and at most one new penalty factor occurs,
costing a bounded factor. This is why the extra ternary digit
and the arbitrary clock multiplier are allowed.

Let M=3^(k+1), V an independent uniform trit, and introduce the
signed measure on residues modulo M

    P_s(v) = E[1_{S_k=s} p(V) 1_{F_k+3^k 2^(−s) V ≡ v}].

We claim ∑_{s≤3k} ‖P_s‖₁ ≪_B k^(−B). Stop at the first
j with S_j≥log₂ M−D log₂ k. Keep 0.7k≤j≤0.9k, overshoot
≤C log₂ k and F_j≤k^C. Taking C>B+6 and D>3C, the discarded
probability is O(k^(−B−1)) by exponential concentration for the
geometric sums, a union bound on the largest exponent and
E F_k=k/3. At fixed j,S_j the retained prefix subprobability
on F_j mod M has largest atom ≤ k^D/M. Indeed 2^S_j F_j is
an integer below M. Given S_j it recovers the word by subtracting
3^(j−1), taking the binary valuation to read the last exponent
and dividing by its power of two, iteratively until the first
exponent follows from the total.

For a fixed slice j,S_j,s, nonprimitive frequencies vanish by
centering V. At a primitive frequency the transform factors into
the prefix transform and a suffix transform since the remaining
terms are 3^j 2^(−S_j) times an independent copy of F_(k−j).
The latter sees a primitive character modulo 3^(k−j+1), with
a bounded multiplier from the sum constraint and final trit.
By (5) its magnitude is O_A(k^(−A)). The sum of squares of the
unnormalized prefix transform is at most k^D by Parseval.
Cauchy and Parseval now bound the slice mass norm by
O_A(k^(D/2−A)). Sum over O(k³) slices with A>D/2+B+4.

Finally the odd inputs whose first k transitions use more than
3k shortcut steps have exponentially small relative count by
the binary parity bijection and binomial tails. For a fixed
reverse word of total s≤3k the odd output from W is

    z = 3^k 2^(−s) W + F_k.

Possible odd outputs occupy one class modulo 2·3^k in this
affine image interval, by inverse legality. Replace the interval
by the one with F_k dropped at cost O(1) endpoints per word
since 0≤F_k≤3^k, continuing the periodic trit mark there.
For fixed s, the signed multiplicity at odd z is 3·2^s P_s(z)
since the word probability is 2^(−s) and one lift fixes the
initial trit. The remainder of the test is determined by z,s
since the used odd count is k. Each period of length 2M runs
once through the residues on odd points. The common interval
has length 3^k 2^(h−s), so summing the absolute multiplicities
costs O((2^h+2^s) ‖P_s‖₁). The endpoint errors over all words
cost O(2^(3k+1)). This gives (4).
