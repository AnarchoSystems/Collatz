# Four simultaneous early drops against a long shadow of −17

**Lean for the finite arithmetic. Conditional paper proof for the
distribution.** T halves evens and sends odd x to (3x+1)/2.
Extend T(0)=0 for residue calculations. Let R indicate reaching 1, with natural density ρ. Write
d=log₂(4/3), n=floor((log₂ X)/d). Take k a multiple of 11,
k≥33, and sample uniformly from

    X ≤ v < 2X,   3∤v,   v ≡ −17 mod 2^k.                          (1)

There is no selection by eventual outcome.

* Every such v stays ≥ v through k steps. Yet 3v, 5v, 7v and 243v
  each fall strictly below v/3 within 31 steps.
* If √n ≪ k in the sense k/√n→∞, and k=o(n), the five labels
  R(v), R(3v), R(5v), R(7v), R(243v) converge jointly to independent
  Bernoulli(ρ) variables.
* In particular, if Collatz fails, for **some fixed δ>0** and all
  large X, taking k=11 floor(δ log₂ X / 11), at least a fraction
  (1−ρ)ρ⁴/2 of (1) miss 1 while all four multiples reach 1.
  This is Ω(X^(1−δ)) simultaneous failures on starts surviving
  a logarithmic clock. The assertion holds for all sufficiently
  small fixed positive δ, with no numerical δ supplied.

For comparison, if k/√n→z finite, the probability of R(v)=0,
R(3v)=1 on (1) tends to

    ρ(1−ρ) [2Φ(z/33)−1],                                         (2)

where Φ is the standard normal cdf. Replacing 3v by 243v replaces
z/33 by 4z/11. Thus the same-multiplier-family disagreements can
have positive limiting frequency here even though their unrestricted
frequency tends to zero. This uses the ternary exponent in the
low-bit cell and not just the real size of the starts.

Compare [simultaneous descents](simultaneous-descents.md) and
[one comparison](one-comparison.md). In particular the implication

    R(3v) and R(5v) and R(7v) and R(243v) imply R(v)

on (1) has an o(1) failure fraction along some sequence with
k/√n→∞, k=o(n) iff Collatz holds, under the analytic inputs.
The filter here is shorter than the two-logarithm filter of those
notes. The latter remains open. Both a nontrivial cycle and an
escaping component force 0<ρ<1 by the same predecessor-density
inputs as [Lean Assurance Lab 355, C1358](https://rstation.ai/problems/collatz/papers/355).

## 1. Exact arithmetic

[ShadowSeventeen.lean](../ShadowSeventeen.lean) proves the first
bullet. In Collatz.ShadowSeventeen, stay iterates lap for k=11m.
One lap takes v+17 to (2187/2048)(v+17) in the translated coordinate.
The theorem drops uses clocks 8,19,25,31 respectively. For example
at 7v, writing v+17=2^31 u, the output is 714256704 u−5, where
3·714256704 < 2^31. The Lean results use neither a density assumption
nor a condition at 3.

For the other bullets, the first k parities of av are those of
−17a since the starting points agree modulo 2^k. Equivalently
follow the mirror map (odd step (3x−1)/2) on 17a. For a=1 the lap is

    17 25 37 55 82 41 61 91 136 68 34

with seven odd inputs. For a=3 the mirror hits 5 in eight steps
and repeats 5,7,10. For a=243 it hits 1 in 31 steps and stays
there. Thus for these three multipliers the respective odd counts
are (7/11)k, (2/3)k+O(1), k+O(1). The successive differences
in rate from the first are 1/33 and 4/11. No count asymptotic
is needed for 5 and 7.

## 2. Transfer from a prescribed prefix to an ordinary grid

The analytic inputs are the single-family common calendar, tie
fusion and label estimates of paper 355 v1, C1356–57, including
the polynomial-offset estimate C89 used there. For the joint
independence conclusion I also use the argument of
[PR 209](https://github.com/AnarchoSystems/Collatz/pull/209),
with the changes in §3 below. These are manuscript inputs. I
have not independently verified their full dependencies. Formula
(2) uses only the single-family inputs.

Here is a coupling valid even for an atypical prescribed binary
word. Fix positive odd a=b·3^h with 3∤b. Allow any residue r in
[0,Q2^k), with Q odd, k+log₂ Q=o(n). For (1) use Q=3 and either
eligible class. Let U be uniform on 2^(−dn)[X,2X) and put

    v = r + Q2^k floor(2^(dn) U / (Q2^k)).
    p = number of odd steps from ar through k,    i=floor(h+p−k/2).

The end effects for the desired uniform progression cost o(1).
The count p is deterministic on this cell. With
r_j=floor(j log_{4/3}3), define the ordinary grid

    Y_l^b(j) = floor(b 2^(dl) U 3^j (4/3)^(−r_j)).

**Claim.** With probability 1−o(1), av and Y_n^b(i) meet while
all values on both paths are still exponentially large. Thus
their labels agree for any fixed eventually invariant label.
All comparisons use the same U across any fixed list of arms.

Bracket the central grid index i by i±ceil(ε√n) for fixed ε>0.
Use decreasing calendar dates D. The actual arm enters at D=2n−k
after its prescribed k shortcuts with position h+p−k/2. A grid
point j enters at D=2(n−r_j) with position j. Every subsequent
step decreases D by one and changes position by its parity minus
1/2. At a common date, with position s, the unrounded multiplicative
value on each path is

    b 2^D 3^(s−D/2) U.

For the actual arm this means propagating a 2^(dn) U through k
steps by gain alone. The discrepancy at entry is ≤ 2^o(n), since
the initial rounding costs at most aQ2^k and the k-step additive
term is at most (3/2)^k. Grid rounding costs at most one.

To check the common-bit experiment let D* be the largest entry date
and e* the least entry exponent s−D/2 (always integral). Set
V=2^D* 3^e* U/Q. Its interval length is 2^(dn+o(n)).
With l=D*−D and e=s−D/2−e* at entry, each grid input is
floor(bQ 3^e V/2^l). For the actual arm, writing e₀=−n−e*,
the quotient in v is floor(3^e₀ V/2^l) if e₀≥0.
To ensure this always, include −n in the minimum defining e*
from the outset. The actual entry state is then

    T^k(ar) + bQ 3^(h+p) floor(3^e₀ V / 2^l)

by parity lifting. Thus after exposing the fraction of V and the
first l integer bits from the bottom, each entering state has
odd coefficient bQ 3^e on the unread quotient. At common dates
the coefficient remains bQ 3^(s−D/2−e*). The first n/5 integer
bits may be treated as Haar, independently of the fraction, up
to exponentially small full-period error since d>1/5. In particular
each arm separately gets fresh fair parities after entry. At a
position tie the difference of states is fixed by the past.

Take a common comparison date 2n−t, with t=o(n) growing much
faster than k+log₂ Q+√n, for instance the ceiling of the geometric
mean of n and that sum. By fair walk concentration every position
has changed by o_P(√n) since entry. Hence the two outer grid paths
strictly bracket both the actual path and the central path with
probability 1−o(1). At this date and through the next n/8 steps
all discrepancies from the multiplicative expressions are polynomially
bounded with probability 1−o(1). Indeed the entry errors are
2^o(t) and marginal log gains after j≥t/2 steps are ≤ −dj/4
except on exponentially small tails. The additive offsets have
expectation O(n) per date by fair bits, so use a union bound.
All values stay large by T(x)≥x/2.

By C1357 (3) and its **calendar fusion** version the two outer
grid paths fuse within n/16 steps after the later grid entry
except at cost O(ε)+o(1). This is an unconditional statement for
the ordinary grid, since U itself was not conditioned. Each
interior path must tie at least one outer path by that fusion,
as position differences are integers with moves of size ≤1.
At the first such tie the state difference is polynomially
bounded except at the preceding error. Apply C89 as in C1356
from the stopping date, using fresh Haar bits and the identical
odd coefficients. The paths fuse within a further n^(1/4)
steps except at cost o(1). Here we test the offset bound at the
stop and use an unconditional union bound, without conditioning
on future outer fusion. All bit and date allowances fit inside
n/5. The outer paths subsequently agree, so both interior paths
meet. Let ε decrease to zero. This proves the claim.

On the three arms b=1, C1357 (2) now gives (2) and its variant
by the calculated index gaps. The two orientations have the same
limit since the marginals tend to the same density. The latter
also follows directly by counting on the real grid interval.

## 3. Several centers diverging in diffusion units

For clarity, the following extension of PR 209 is needed. Take a
fixed list of grids Y_n^b(i), allowing repeated base multipliers b,
with all i=o(n). For equal b require |i−i'|/√n→∞. Then the labels
tend jointly to independent variables of the respective densities.

Here are details of the changes to that proof.

* In each window m to n with m/100 ≤ n−m ≤ m/40, recenter each
  family separately about its index i. Use bounded displacements
  in units √m. Entry dates now shift by o(m). The common binary
  experiment of §1 still covers the window, with 2(n−m)+o(m)
  bits and interval log length ≥ dm−O(1). Centering by i changes
  neither the increments nor the scalar conditional estimate, which
  is uniform in the index. The order comparisons for the reverse
  thresholds are within a family, where the entry date differences
  at one level are still O(√m).
* In §2 discard o(m) initial overlap steps, chosen to dominate
  m^(3/4) and all absolute centers. With high probability the
  absolute position gaps are ≤ twice the largest absolute center
  plus O(m^(2/3)), by the marginal walks. Thus the higher arm's
  elapsed odd count exceeds the gap and 3^gap ≤ 2^elapsed as
  required. The numerator and rounding estimates are unchanged
  by large centers because each rounded grid input is still
  within one of its multiplicative value. For distinct b the
  holding estimate is unchanged. For equal b no holding estimate
  is needed. With high probability neither marginal position ever
  deviates from its own start by a quarter of the initial gap
  between centers, by the walk maximal inequality. Thus every
  overlapping gap is ≫ √m and the same large-gap offset count
  applies (the coefficient b is prime to three).
* Distinct partition intervals overlap for o(m) dates, sufficient
  for the martingale limit. This proves the one-start-per-family
  per-interval assertion of §2. The reverse-threshold proof in
  §3 uses only that assertion, scalar conditioning and within-family
  order, so gives the same independent conditional Gaussians.
  In §4 the grid replacement and long averages are uniform in
  the index by C1357. For any fixed number of windows independent
  Gaussian displacements of size O_P(√n) preserve the hypotheses
  after fixed truncation. Thus the same iteration proves the claim.

Apply this to b=1,1,1,5,7. The three repeated-base indices separate
by much more than √n and all five are o(n). This proves the
independence assertion. Finally if the power-depth lower bound
failed for arbitrarily small fixed δ, take δ_j→0 and arbitrarily
large violating X_j with δ_j√(log₂ X_j)→∞. These depths satisfy
the independence hypotheses, a contradiction.

**Limits and controls.** Negative cycles supply the prescribed
prefixes. Changing to the mirror map at the positive inputs
invalidates these particular residues and the external outcome law
has not been assumed for the mirror or +5. The calculation does
not show that the surviving start misses 1. It shows what would
have to occur even with four early drops if any counterexample
exists. In particular there is no estimate at a depth comparable
to the entire binary length with constant one.
