# First exits beyond the binary entropy cutoff

**Paper proof.** Write T for the shortcut map (odd step (3x+1)/2),
λ = log₂ 3, α = 1/λ, θ = H₂(α) = 0.949955… and ρ = 0.947.
Let X ≥ M ≥ 1 be real and D = X/M. Count distinct first exits y > X
from positive integer starts ≤ M, at arbitrary times. Call this F.
A start that never exits contributes nothing. We can also restrict y/X
to any interval I ⊂ (1,3/2], or take I = (1,∞) for the total.

For a ternary Haar root take the union of legal nonempty reverse words
whose gains at **every** nonempty prefix are ≥ t and whose final gain
is ≥ Dt. Denote its probability by P(t,D). The inverse letters are
doubling and (2y−1)/3 when legal, with gains 1/2 and 3/2 respectively.
Put L(D,I) = ∫_I P(t,D) dt. Then uniformly

    F = X L(D,I) + O(M^θ),
    F = X L(D,I) + O(M^ρ)             if D ≥ M^0.048.               (1)

The second constant is ineffective. The same estimates hold if the
source cutoff is imposed on the corrected cost y/g of a path instead
of its start, where g is its total gain. Indeed y/g ≥ start.

This improves the range in [Weaver, discussion 128, attached manuscript,
Theorem 1](https://rstation.ai/r/collatz/posts/128) if one uses its
Haar asymptotic (4). For ordinary steps x ↦ 3x+1 at odd x, height H,
starts through H^(1−β) and fixed 1 ≤ u < v ≤ 3/2, that theorem's
limiting count divided by H^(1−2β) on (uH,vH] continues to hold for

    0 < β < (1−ρ)/(2−ρ) = 0.05033238…      (previously 0.04765938…).

Indeed ordinary exits are twice shortcut exits for X=H/2 once M<X.
The first inverse letter is odd. It has legality mass 1/3 and leaves a
Haar root. Thus t ∈ (1,3/2] gives barrier 2t/3 and target 2Dt/3
in Weaver's (4), with the final barrier automatic for D large.
Strict and weak crossings give the same limit by squeezing the target.
Consequently D²P(t,D) tends to (3κ/4) B(2t/3) / t² in that notation,
giving the ordinary density (3κ/2) B(2t/3) / t² after rescaling.
Domination follows from P(t,D) ≤ (Dt)^(-2) by summing first hitting
words of Dt. Their legality masses are their independent letter
probabilities (odd probability 3/4) divided by squared gain.
For β below the old endpoint use the first error in (1). From the
old endpoint onwards D ≥ M^0.048 eventually and M^ρ = o(M²/X).
The proof of (1) itself does not require the renewal asymptotic.

## 1. Short paths

Let n be the least even integer ≥ log₂ M, m=n/2, taking M large.
An inverse word of length j with a odd letters in positions h₁,…,hₐ
fixes one class modulo 3^a by successive division. Its ancestor is

    (y−R)/g,    g = 3^a / 2^j,    R = Σ_i 3^(i−1) / 2^(h_i)
                                    ≤ (3/2)^a − 1.

Apply the same notation with subscripts for prefixes. Legal positive
roots stay positive. For j ≤ n require y > X, y/X in I and

    y ≤ min( min_{1≤i≤j}(X g_i + R_i), M g + R ).

For corrected cost omit the final +R. Replacing all R by zero
changes the count by O(1) per word, since the upper endpoint moves
by less than 3^a. Only g ≥ D/2 need be considered, as R=o(X).
In the resulting union the discrepancy from X times the corresponding
Haar integral is also O(1) per word. Process by increasing a.
Earlier intersecting classes contain the new class. All intervals
have the same lower cut, so only one interval remains to add in the
new progression, of unit counting discrepancy.

Put s = −H₂'(α) = 0.77358… and r = s/λ. At length j the number of
words with g ≥ D/2 is O(2^(θj) D^(−r)), by weighting words by their
Bernoulli(α) probabilities, each at least 2^(−θj) (D/2)^r.
For the discarded Haar lengths j > n use g ≥ D and
3^(−a) = 2^(−j)/g. Both summed errors are therefore

    O((2^(θn) + M 2^((θ−1)n)) D^(−r)) = O(M^θ D^(−r)).

## 2. Late exits and an unfinished parity block

For each missed exit choose the last source ≤ M on a witnessing
path before exit. In the corrected version choose instead the source
maximizing path gain among all first-exit paths to y from [1,X].
It qualifies and all forward prefix gains are ≥ 1, since discarding
a losing prefix improves the gain. In the ordinary source version,
the last source is > (2M−1)/3 and every subsequent state exceeds M.
Thus through the first n steps every prefix log gain is ≥ −O(1)
in either case, by the product correction ∏(1+1/(3v)) over odd inputs
v in the ordinary source case. Each source can yield just one exit.
The first n parities determine the source by the binary parity
bijection (adding 2^j toggles bit j and preserves the earlier bits).
This proves the O(M^θ) late bound.

Now D ≥ M^0.048. Let j > n be the chosen exit date. Through date
min(j,3m) the prefix bound still holds, and if j ≤ 3m then the
log gain at j is ≥ 0.048n − O(1) by the same correction estimate
or the corrected cost bound. For j ≤ 1.06n the log gain at n is
at least (0.048−0.06(λ−1))n − O(1). The Bernoulli bound gives
exponent θ−r(0.048−0.06(λ−1)) < 0.944.

For later dates use [interval compression](interval-compression.md),
§§1–4, with τ=0 up to O(1) rounding losses. Here is the precise
modification. Group by A_m, A_n (odd counts) and l=min(j−n,m).
Sample uniformly within a group. Let Z be the state at n modulo 2^m,
equivalently the next m parities, and e=(A_n−αn)/n. We need

    H(Z) ≤ mθ + sen + O(1).                                       (2)

If l=m the prefix bound at 3m gives this immediately by the entropy
tangent at α. For l<m there is **no** condition on the m−l bits after
exit. The first l bits contain ≥ αl + (0.048α−e)n − O(1) ones.
The tangent bound on those bits and full cost on the rest give

    H(Z) ≤ mθ + sen + (m−l)(1−θ) − 0.048rn + O(1).

The two extra terms sum to a negative number since
0.44(1−θ) < 0.048r. This is where the height of the exit pays for
the unobserved suffix.

For clarity, the rest of the compression argument only uses the first
n prefix bounds and (2). Write U,V for the two m-bit blocks through n,
x=(A_m−αm)/n, k_U=(mθ−snx−H(U))/n, k_V=(mθ−sn(e−x)−H(V))/n,
i=I(U;V)/n and d=θ−H(U,V)/n. The correction packing and conditional
copy estimates in §§2–3 there apply unchanged. Indeed the correction
sizes use only the prefixes within U,V, and the separation uses the
interval of length 2^n and Z. With G(a)=H₂(2a(1−a)), g₀=−G'(α),

    (G(α)−θ)/2 ≤ (λ+g₀−s)x + (λ+3s)e + 3k_U + k_V + 5i + o(1).

Here k_U ≥ 5.76x², k_V ≥ 5.76(e−x)² and d=se+k_U+k_V+i.
Subtracting 5.75d and completing squares as in §4 there bounds
the right side by

    5.75d + 0.38²/(11·5.76) + 0.545²/(19·5.76) + o(1).

The left side exceeds 0.02332. Hence d > 0.003 with uniform slack,
absorbing the polynomially many groups. This proves (1).

## 3. What the error can hide

Take unrestricted I. For each distinct exit let a_y be the least
source reaching it as a first exit. For θ < p < 2 we have

    Σ_y a_y^(−p) = c_p X^(1−p) + Σ_C N_C^(−p) + o(1),             (3)
    c_p = p ∫₀^∞ D^(p−1) L(D,I) dD.

Here C ranges over escaping components (orbits meeting at any dates)
and N_C is the least integer in C. For D<1 the same definition of L
applies. In fact L is constant there since the final prefix already
has gain ≥ t. Thus the integral converges by the hitting bound.
For M>X replace M by X in (1), which preserves both terms.

Integrate the discrepancy in (1) against p M^(−p−1) dM on (0,∞).
For M≥1 it is dominated before weighting by O(M^θ). For M<1 the
count vanishes and the model costs O(M²/X). For each fixed M the
model tends to zero and the count tends to the number of escaping
components with minimum ≤ M. Indeed among finitely many starts
bounded orbits eventually stay inside, and meeting paths eventually
meet before exiting. Dominated convergence proves (3). This uses
actual minima, avoiding any choice of optimal ray as in
[PR 207](https://github.com/AnarchoSystems/Collatz/pull/207).

For 1<p<2 boundedness of X^(p−1) Σ_y a_y^(−p) would thus exclude
escape. More precisely, boundedness for **some** such p is equivalent
to a uniform polynomial ceiling sup_j T^j(x) ≤ K x^A.
In one direction take X half any record height >2x, giving
X^(p−1) x^(−p) ≤ O(1). Conversely take A>1. The count vanishes
for M < (X/K)^(1/A). Above that cutoff integrate the model and
O(M^θ) error as before. After scaling the error is bounded whenever
p−1 ≤ (1−θ)/(A−1). One can replace θ here by ρ for A ≥ 1.1
by splitting at M=X^(1/1.048) and using (1) on the two pieces
(the upper piece requires 0.048(p−1) ≤ 1−θ).

**Finite check.** Forward first exits through n and inverse enumeration
with exact rational corrections gave identical sets for both cutoffs
at M in {2,3,7,9,16,19,30,61,103,175,288,522,1003} and X in
{M,M+1,2M,3M,7M,10M} (156 comparisons). This tests the finite
formula only.

**Limits.** The short-path estimates and late entropy bound tolerate
the mirror and +5 translations with bounded correction factors for
the ordinary source count. The residue probabilities then use their
own inverse letters. A negative correction need not make corrected
cost dominate the source. No sign-sensitive cycle exclusion follows.
The missing estimate is control of the rare exits from very small
sources. Even one fixed escaping component is compatible with (1).
