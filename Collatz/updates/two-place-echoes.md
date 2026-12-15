# A repeated block tests two values of the inverse parity series

**Paper theorems.** Let w be an infinite binary word with limiting
one-frequency p. Put a_t = Σ_{j<t} w_j, λ = log₂ 3, α = 1/λ, and

    g_t = 3^(a_t) / 2^t,
    S_t = Σ_{j<t, w_j=1} 2^j / 3^(a_j+1),
    X = −lim S_t in Q₂.

For p > α put S = lim S_t in the reals. The minus sign in X is
intentional. The two limits need not agree even up to sign.

Call a repetition long if two starts i < j have identical next
ceil(ε j) bits for some fixed ε > 0. Overlap is allowed.

* If w is not eventually periodic and has long repetitions for
  unbounded j, then **X is transcendental** when p ≤ α. When p > α,
  **at least one of X and S is transcendental**.
* In particular, suppose a positive integer escape has limiting
  parity density p > α. If its real normalized height
  C = lim T^t(x)/g_t is algebraic, the longest agreement among
  distinct starts up to N is o(N). Moreover, **some suffix is Full**
  in the sense of [the height-history test](../../obstructions/observations/OBSERVATIONS.md#one-fixed-start).
  The Full conclusion only needs lower density strictly above α.
* For p > α and algebraic C, fix any finite set P of primes and
  an integer r. In any nonzero integer combination of at most r
  states at times ≤ N with integer coefficients of log size o(N),
  the P-part has log size o(N). This includes differences between
  states and shifts by small integers (include time zero and clear
  its fixed factor). Thus a single family of exponentially large
  prime-power divisors of such combinations forces transcendence.

Here T takes x/2 on even inputs and (3x+1)/2 on odd ones. For an
ordinary orbit X=x and C=x+S. The last two assertions are conditional
restrictions on a hypothetical escape. They supply no reason for C
to be algebraic.

## Relation to the literature

The inverse series is the one in [López and Stoll](https://arxiv.org/abs/2101.12747).
This argument does not use their Theorem 1 or transfer irrationality
from one completion to another (see the [repository caveat](../Envelope.md#literature-boundary)).
It tests algebraicity in the two completions by different linear
forms. Compare [paper 69](https://rstation.ai/problems/collatz/papers/69)
on morphic parity and [paper 173](https://rstation.ai/problems/collatz/papers/173)
on low factor complexity of rational trajectories. Here even a
single pair of matching blocks at each of arbitrarily sparse scales
suffices. There is a frequency hypothesis and, above the critical
density, a disjunction. No morphism or bound on the total number
of different words is required.

## 1. Two readings of the same correction

Write B_t = g_t S_t. This is a dyadic rational with numerator of
O(t+1) bits using denominator 2^t. Over Q₂,

    X_t = B_t + g_t X = −Σ_{j≥t, w_j=1} 2^(j−t)/3^(a_j−a_t+1).

It is integral at 2 and has parity w_t. It satisfies
2 X_(t+1) = 3^(w_t) X_t + w_t. Thus any k initial bits of the
tail specify X_t mod 2^k, and equal states force equal infinite
tails. In particular for an integer trajectory the initial X is
the integer itself by prefix congruence.

In the real place set s = S for p > α and s = 0 otherwise. Then

    max_{0≤t≤N} |B_t − s g_t| ≤ 2^o(N).                          (1)

Indeed log₂ g_t = δt+o(t) for δ = λp−1. When δ>0 use the tail:
for 0<η<δ the terms are bounded in total by
O_η(2^((δ+η)t) Σ_{j≥t} 2^(−(δ−η)j)). When δ≤0 use the prefix,
whose terms are bounded by 2^(δ(t−j)+o(N)) uniformly for j<t≤N.
In particular no real convergence is required at equality.

## 2. A small linear form at 2

Suppose X and s are algebraic in their respective completions.
For fixed r and integers c_l of log₂(1+|c_l|)=o(N) with dates
t_l ≤ N, we claim

    Y = Σ_l c_l X_(t_l) ≠ 0   implies   v₂(Y) = o(N).            (2)

Use the [p-adic Subspace Theorem, Evertse notes, Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf).
We spell out the dependence issue since simply assuming all the
slopes independent could discard short lags.

Suppose v₂(Y) ≥ ε N on an infinite sequence. Remove zero coefficients
and stabilize the count. Write D = Σ c_l B_(t_l), G_l = c_l g_(t_l).
All coordinates are rational, integral outside 2 and 3, and have
height 2^O(N). For each G_l,

    ∏_{v=∞,2,3} |G_l|_v ≤ |c_l| = 2^o(N),   |G_l|₂ ≥ 2^(−o(N)).

Pass to a diagonal subsequence on which every fixed rational linear
relation between the coordinates eventually holds or eventually
fails. Take a basis of the G sequences over Q modulo eventual equality
from the G list itself. Thus every G has a fixed rational expression
in the basis on a tail.

If D is independent of that basis, use D and the basis as vector.
Keep coordinate forms everywhere except for the D row, using

    D − s Σ G_l   at infinity,      D + X Σ G_l   at 2.

These forms are fixed and independent at each place. The first is
≤ 2^o(N) in absolute value by (1), the second has norm ≤ 2^(−εN),
and |D|₃ ≤ 1. Thus the product of all form norms is exponentially
small. Clearing to primitive integers cannot increase it by the
product formula and integrality outside the chosen places. The
primitive height is at most exponential, so the Subspace Theorem
gives a fixed rational dependence infinitely often, a contradiction.

Consequently D belongs to the basis span. Now Y is a fixed algebraic
linear form on the G basis at 2. Some coefficient is nonzero since
Y ≠ 0. Replace the corresponding coordinate at 2 by this form.
Again the product is exponentially small, by the lower bound on
the replaced norm. This is impossible by the same theorem, or just
the displayed lower bound in dimension one. This proves (2).
Applying (2) to X_j − X_i gives the repetition theorem with N=j.
It also rules out agreement at proportional length with a moving
rational start of odd denominator and log height o(N), unless the
state actually equals that rational: include a constant coordinate
1 among the G basis candidates and the small integer shift in D,
leaving it out of the slope sum. Bound (1) still costs only 2^o(N).

In the escape case with p > α and algebraic C, even the minimum
Hamming distance between distinct starts up to N on their next
ceil(ε N) bits tends to infinity for each ε>0. Otherwise boundedly
many mismatches leave a linear-sized exact run between mismatches,
at two starts still O(N) and with the later start unbounded
(a bounded pair would give equal tails). Thus under these additional
hypotheses the positive fraction of unique dates in
[local repeats](local-repeats.md) becomes eventual uniqueness:
for fixed clock radius R the two start indices are comparable,
since log₂(x_i+1) grows linearly and the clock is harmonic.

## 3. Other primes for integer orbits

Now x_t = T^t(x) is a positive integer. Put Y = Σ c_l x_(t_l).
For a fixed prime q suppose Y ≠ 0 and v_q(Y) ≥ εN. Use the same
basis extraction, now with Y in place of D and places ∞,2,3,q
without duplication. If Y is independent, replace its row only at
infinity by Y − C Σ G_l. The finite-place product of the Y rows
is exponentially small by integrality. This contradicts independence
as before. Hence Y is a fixed rational combination of basis G's.

In this combination each participating date is o(N). Otherwise on
a subsequence a participating coordinate has |G_l|₂ ≥ 2^(ηN)
for some η>0. Replacing it at 2 by Y costs at most 2^(−ηN)
relative to the old norm, since Y is integral. This is again
impossible (in dimension one use proportionality). All remaining
terms therefore have height 2^o(N), as does Y, contradicting
the q-divisibility. Summing over finitely many q proves the claim.

## 4. A sign-sensitive consequence

Even if the density does not exist, suppose liminf a_t/t > α.
Then g_t ≥ 2^(ηt) eventually for some η>0, C=x+S exists, and

    0 < C − x_t/g_t = S − S_t = O(2^(−ηt)).

Write U_t for the next power of two strictly above x_t. If a
finite forward multiplier from x_t ever takes the normalized value
above U_t, then

    x_t/g_t < U_t/g_t < C.

Indeed x_n/g_n increases to C, and the forward multiplier used
to normalize is g_n/g_t. Thus infinitely many such origins give
exponentially accurate rational approximations U_t/g_t to C by
units supported on 2 and 3. If C is algebraic this is impossible:
use the vector (U_t/g_t,1) with coordinate forms at 2 and 3
and replace the first row at infinity by the first coordinate
minus C times the second. Its product is O(2^(−ηt)), its height
at most exponential, and no constant ratio strictly below C can
recur infinitely often. Hence a tail satisfies Below at every cut,
which is Full by [full_iff](../../obstructions/observations/Ceiling.lean).

A positive cycle has negative nominal drift over a lap and repeating
parities, so these escape conclusions do not apply. For the mirror
the normalized sequence decreases and the upward crossing test is
automatic even on cycles. The algebraic approximation obstruction
itself survives sign reversal. For fixed +5 the inverse series is
scaled by five and the upward argument still works with the
correspondingly scaled correction. Thus the analysis does not yet
isolate +1 from all other positive translations.

## Finite checks and open input

For all 8,190 nonempty words through length 12 the finite coding
identities were checked at the canonical residue, including 458,748
pairs of cuts, and one four-term combination per word. These checks
do not certify the Subspace Theorem argument or the asymptotics.
The remaining obstacle is that a growing orbit may have a
transcendental normalized height and may lack long repetitions.
