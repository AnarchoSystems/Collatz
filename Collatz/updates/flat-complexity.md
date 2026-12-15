# Drift and the rationals that can predict a Collatz window

**Paper theorems, ineffective.** Use the shortcut map T on positive
integers, with T(x)=x/2 for even x and (3x+1)/2 for odd x. Put
x_t=T^t(x), h_t=log₂ x_t, λ=log₂ 3 and α=1/λ.

Take prefixes of an escape, or least laps of nontrivial cycles with
minimum tending to infinity. Suppose the empirical parity laws converge
on finite words to a stationary law whose time average of the bit is
α almost surely. For example, an ergodic limit of mean α suffices.
Mixtures are allowed when all components have mean α. In fact only
the local flatness in §3 is used. **Merely** having limiting odd
frequency α would not justify this use of the ergodic theorem.

Under this hypothesis, outside o(N) of the N dates, the following
hold for each fixed choice of parameters and positive tolerance.

* Predicting the next floor(h_t) parity bits by starting T on a rational
  u/d with odd d>0 requires log₂ max(|u|,d) ≥ (1/4−ε)h_t.
  More generally for floor(θ h_t) bits, 0<θ≤1, replace 1/4 by

      max_{K≥2 integer} (Kθ−1)/K².

  With an **integer** predictor the coefficient is θ. Negative
  predictors are included. These are lower bounds on the rational
  approximation complexity of the low binary digits of x_t, in the
  sense of [Klapper and Goresky](https://www.cs.uky.edu/~klapper/pdf/fcsr.pdf).
* In any fixed integer base b≥2, no substring of length ≥ε h_t
  anywhere in the ordinary numeral has period ≤c h_t for a sufficiently
  small c=c(b,ε)>0. In particular runs of a single digit have maximum
  length o(h_t) in density. Use actual digits without left padding.
* There is also no period ≤c h_t for the initial floor(ε h_t) parities
  for sufficiently small c=c(ε)>0. This permits moving periods and
  moving words, including periods growing linearly with bit length.

These restrictions apply even at heights beyond every polynomial
in N. They complement the signed weight estimate of
[PR 182](https://github.com/AnarchoSystems/Collatz/pull/182):
large total weight alone leaves room for a long constant substring.
The argument below does not assume the external digit estimate there.
It uses the normalized coordinates from [periodic mass](periodic-mass.md)
with **different rational denominators at different dates**.

## 1. A local bound at fixed primes

Let S be a fixed finite set of primes containing 2 and 3, and [w]_S
the largest positive divisor of |w| supported on S for w≠0.
Fix 0≤B≤A<1 and an integer K≥2. Write

    C_K(A,B) = (K−1)A + (K²−K+1)B.

Consider a sequence of windows of O(n) steps with all log heights
n+o(n) uniformly, n→∞. In each choose K dates t_i in increasing order
at least 4n steps apart. Choose any reduced fractions u_i/d_i, with
0<d_i≤2^(Bn+o(n)) and |u_i|≤2^(An+o(n)). Then

    Σ_i log₂ [d_i x_(t_i) − u_i]_S ≤ (1+C_K(A,B)) n + o(n).    (1)

The errors may be taken sequentially, with no rate. In particular
if Kθ > 1+C_K(A,B), there cannot be K such separated dates with
individual savings ≥(θ−o(1))n.

**Proof.** Reset time to zero at the window start. Let a_t count
earlier odd inputs, M_t=2^t/3^a_t. Then M_t=2^o(n) uniformly by
the height formula, since the total log correction is O(n 2^(−n+o(n))).
Moreover M_t x_t changes by M_t/3 on odd steps and zero otherwise.

Put r_i=u_i/d_i, X_i=M_(t_i)(x_(t_i)−r_i), D=∏ d_i and take
integer coordinates Z_i=3^(a_last) D X_i where a_last is the
odd count through the window. All coordinates are nonzero and of
size ≤2^O(n). At each prime of S use the coordinate forms. At
infinity use Z_1 followed by successive differences Z_i−Z_(i−1).

Write w_i=d_i x_(t_i)−u_i. The product of local absolute values
of the forms is exactly

    D^K (∏ [d_i]_S) / [D]_S^K · (∏ [w_i]_S)^(−1)
       · |X_1| ∏_{i=2}^K |X_i−X_(i−1)| / ∏ M_(t_i).

Indeed the 3-power cancels and each M is a positive S-unit.
The denominator correction (∏ [d_i]_S)/[D]_S^K is at most one.
Here |X_1|≤2^(n+o(n)), and each difference is bounded by
2^o(n) max(1,|r_i|,|r_(i−1)|) by the increment formula.

For H≥Q≥1 bounding all numerator magnitudes and denominators
respectively (H also bounds denominators),

    D^K ∏_{i=2}^K max(1,|r_i|,|r_(i−1)|)
       ≤ H^(K−1) Q^(K²−K+1).

Each maximum is ≤ H/min(d_i,d_(i−1)). After writing d_i=Q z_i,
use min(z_i,z_(i−1)) ≥ z_i z_(i−1), since z_i≤1 and each z_i
occurs at most twice in the resulting denominator. Taking H and Q
at the stated height scales yields C_K. This accounting matters
even when the denominators are pairwise coprime.

If (1) fails by a fixed multiple of n, the product is exponentially
small. Divide out any common gcd, which only decreases the product
or leaves it unchanged by the product formula. The
[p-adic Subspace Theorem, Schlickewei, Evertse notes §1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf)
gives a fixed nontrivial rational linear relation on a subsequence:
the forms at each place are fixed independent lists and the height
is at most exponential. This is impossible. Indeed

    v₂(X_i) = t_i + v₂(w_i) − v₂(d_i)
        lies between t_i−Bn−o(n) and t_i+(1+B)n+o(n).

Thus consecutive valuations increase by at least n−o(n), even
allowing even denominators. In a fixed relation the first nonzero
term has uniquely smallest valuation. This proves (1).

## 2. Passing from separated dates to density

Call a date bad if there is a fraction satisfying the bounds at its
own h_t and log₂ [d x_t−u]_S ≥ θ h_t−O(1). Assume Kθ>1+C_K.
Fixed multiplicative constants in the size bounds are harmless.
We show bad dates have density zero given local flatness.

For any fixed R, outside o(N) dates we can look ahead R h_t steps
with log heights h_t+o(h_t) uniformly, as proved below. Discard
the exceptions and bounded-height dates. Scan chronologically.
At a retained bad date take a window of floor(R h_t) steps and
resume after it. In this window all bad dates use bounds with
n=h_t and o(n) errors. By (1), for large n they are covered by
at most K−1 intervals of length ceil(4n)+1: greedily take the first
remaining date and delete this many positions. Otherwise a sequence
of violating windows would contradict (1). Thus the upper density
is ≤ 5K/R, and R is arbitrary. For cycles one may first repeat
each lap enough times to make the final overhang negligible. For
escapes the end effect is negligible by §3.

## 3. Why the drift hypothesis suffices

Let f_t=λ [x_t odd]−1. For a fixed integer l write g_t for the
absolute mean of the next l values of f. The mean of g_t over
the sample tends, for fixed l, to the corresponding expectation
under the limiting law. This expectation tends to zero as l→∞
by bounded convergence and the assumed time averages.

Except on at most O(Σ g_t / η) dates every forward partial sum of
g from that date within the sample is ≤η times its length. Indeed
greedily take the first violation and skip its witnessing interval:
the disjoint intervals cover all violating starts. The final l
positions can be padded using the actual orbit. On any such good
start, for every j≤R h_t within the sample,

    |Σ_{s=t}^{t+j−1} f_s| ≤ η R h_t + 2l,

by replacing f by its sliding means and paying for the endpoints.
The log increment differs from f_s by O(1/x_s), uniformly small
on high tails. For an escape h_t→∞ and max_{t≤N} h_t=o(N),
the latter by the limiting mean α and the log formula. This
justifies discarding end windows. For cycles take periodic samples
of length much greater than the maximum bit length. For any fixed
relative tolerance take η small, then l large and finally N large.
Diagonalization gives the uniform o(h_t) conclusion off o(N)
dates for each R. No mixing or convergence rate is used.

## 4. Consequences

Matching k shortcut bits for a rational with odd denominator is
equivalent to 2^k dividing d x_t−u. Each common parity step lowers
the 2-adic valuation of a nonzero difference by one. Apply §2
with A=B below (Kθ−1)/K². For integers use B=0 and any A<θ,
choosing K sufficiently large. A periodic parity word of period
l has a rational phase with denominator dividing 2^l−3^a, where
a counts the ones. Its numerator before reduction is a branch
correction of size ≤3^l, by induction. The denominator is odd
and the phase follows the prescribed bits by solving the branch
equation modulo 2^l and repeating. Thus sufficiently short periods
would give forbidden rational predictors.

For the numeral statement set ε'=ε log₂ b and take 0<ε'<1
(decrease ε if needed). A periodic substring starting s digits
from the low end and of length m≥ε h_t, period l<m, gives

    (b^l−1) x_t ≡ u mod b^(s+m),       |u| ≤ 2 b^(s+l).

Indeed write the lower s digits as w and the repeated l-digit
block as v, starting at its low end. Then u=(b^l−1)w−b^s v.
The gcd removed on reduction is prime to b. Include the primes
of b in S. Bin s log₂ b / h_t into a fixed finite mesh of width
γ with lower edge z. If l log₂ b ≤ γ h_t, we can take

    θ=z+ε',    A=z+2γ,    B=γ.

The upper edge of the substring is at most h_t+O_b(1) in bits,
so A<1 for small γ. Choose K>2/ε', then γ sufficiently small:
Kθ−1−C_K(A,B) ≥ Kε'−1−(K²+K−1)γ > 0.
Apply §2 in each bin. This proves the claim with c=γ/log₂ b.

## Checks and limitations

Local exact checks tested the product identity and denominator
inequality on 750 sampled coordinate systems and the common-step
valuation rule through 3063 matching steps for translations +1,
−1 and +5. Another 38650 tests checked the substring congruence
in bases 2, 3, 5 and 10. These are arithmetic checks only. The asymptotic
arguments are not formalized. The increment and valuation proofs
survive both controls on positive high trajectories, multiplying
the correction by the fixed translation.

This leaves two separate gaps. A counterexample may have nonzero
local drifts even if the global drift vanishes. And high rational
complexity does not itself force descent. The open question is
whether the residue patterns required to sustain critical drift
can supply predictors below the bounds in §1.
