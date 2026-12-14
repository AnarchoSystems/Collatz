# Escape in a factor-three exponential envelope

[Issue 35](https://github.com/AnarchoSystems/Collatz/issues/35) concerns
the shortcut orbit xᵢ of a positive integer. Can a fixed c > 0 and
R > 1 satisfy c R^i ≤ xᵢ ≤ 3c R^i for all sufficiently late i?
The endpoints are included. Each shift of the trajectory has its own
scale, unlike the shared intervals in [Tracking.lean](Tracking.lean).

## Statement and scope

No positive integer orbit can do this. In fact, for **any** R > 0,
fitting the entire future between c R^i and 3c R^i is possible only
from 1 or 2, and then R = 1. This last assertion about real constants
is an informal consequence of a checked integer theorem.

[Envelope.lean](../optional/sieve/Sieve/Envelope.lean) uses Std.
In namespace `Collatz.Envelope`, `Compatible n` means that for all
nonnegative i, j, d, e the orbit starting at n satisfies

    x_(i+d)^e x_j^d ≤ (3x_i)^e (3x_(j+e))^d.                 (1)

Indeed the envelope implies x_(i+d) ≤ 3 R^d x_i and
R^e x_j ≤ 3 x_(j+e). Raising to e and d and multiplying cancels
the scale. This is the only implication about real powers needed.
For positive starts the following are checked.

* `no_envelope` and `tail` rule out (1) on an escape and on every
  tail of one. No growth assumption is needed.
* `classify` and `trivial` give (1) exactly for n ≤ 2.
  These orbits alternate between 1 and 2. Boundedness above and
  below then forces R = 1 in the real statement.
* `eventual` says the orbit satisfies (1) on some tail exactly when
  it reaches 1. There is no proof here that all trajectories have
  such a tail. Wider envelopes and irregular escape remain open.
  In particular this does not exclude all uniform expansion.

## Escape proof

### Finite imbalance

`imbalance` concerns k+2 rows Fᵢ of natural numbers indexed by cuts
0 through k. Each begins at zero and the rows are distinct. There
must be two cuts u < v and two rows whose increments between those
cuts differ by at least two.

Otherwise, for any pair of rows the difference between their values
has span at most one as the cut varies. The difference is zero at
cut zero. Thus one row is pointwise below the other and each entry
differs by at most one. Sum each row over cuts 1 through k.
Two sums differ by at most k, and equality of sums forces equality
at every cut by pointwise order. The sums modulo k+1 would therefore
give k+2 distinct residues. This is the balanced-word counting
argument with no infinite-word assumption.

Apply it with row length 10k to the cumulative odd counts of the
10k+2 blocks beginning at times k through 11k+1, for k positive
and n < 2^k. All these starts are below 2^(10k) since 11k+1 ≤ 12k
and 3^12 ≤ 2^21, by [Factors.ahead](Factors.lean). Equal parity
blocks would force congruence modulo 2^(10k), hence equality,
impossible on escape. Thus `segments` gives two length-d segments
starting at times at least k, where 1 ≤ d ≤ 10k. One has at least
p+1 odd inputs and the other at most p−1.

### A cubic floor follows from (1)

The first 18n+2 distinct positive states already include some
x_e > 18n with 1 ≤ e ≤ 18n+1. Comparing that segment with all
other length-e segments in (1) gives x_(i+e) ≥ 2x_i. Hence
x_i ≥ 2^r for r = ⌊i/e⌋. If i ≥ (16+200(2e)³)e then
r ≥ 16+200(2e)³ and i ≤ 2er, so

    x_i ≥ 2^r ≥ r^4 ≥ 200 i³.

The fourth-power estimate follows by induction from 16. The Lean
proof chooses e by unboundedness and uses this threshold for that e.
On paper k ≥ max(n+1,(16+200(2E)³)E) with E = 18n+1 suffices
for all later samples. For an envelope beginning at a later time
n here denotes the first state of the tail. No knowledge of c or R
is needed.

### Comparisons at consecutive scales

For a high segment beginning at i put X = 3x_i and
Y = 2^d x_(i+d). The positive affine correction gives

    3^p X < Y.                                               (2)

Strictness matters at width exactly three. For the low segment
beginning at j put Z = 3 · 2^d x_(j+d). For every 1 ≤ r ≤ 20k,

    k Z^r ≤ (k+1)(3^p x_j)^r.                               (3)

To see this, write A = 2^d x_(j+d) = 3^a x_j + C. If all inputs
are at least m, `Capacity.charge` gives 3mC ≤ aA. With
m = 200k³ and D = 2kr, we have (D+1)d ≤ 3m. Thus
(D+1)C ≤ A, so DA ≤ (D+1)3^a x_j. Now a+1 ≤ p. Applying
[NearReturn.repeat_close](Powers.lean) gives (3).

Compare the high segment at scale k with a low segment of length e
and parameter q at scale l. When d ≤ 20l, (1) and (3) give

    l Y^e ≤ (l+1) 3^(qd) X^e.                               (4)

The powers of two cancel since (2^d)^e = (2^e)^d. By (2), pe ≥ qd+1
would force 3l < l+1. Thus pe ≤ qd. At consecutive positive scales
both length tests hold, so the reverse comparison gives equality.
By induction the ratio p/d is constant for all these scales.

Fix the first high segment. For arbitrarily large l use (4) with
pe = qd. It says l Y^e ≤ (l+1)(3^p X)^e. But Y and 3^p X are
integers, and Y ≥ 3^p X+1, so even the first power violates this
bound as soon as l > 3^p X. Higher positive powers only enlarge
the ratio. This contradiction proves `cubic` and completes the
escape argument.

## Repetition and controls

When a state repeats, fix a return of length e. In (1) use arbitrary
multiples of that return as the first segment. For any fixed second
segment of length d this forces x_j ≤ 3 x_(j+d), since otherwise
a ratio above one raised to these multiples eventually exceeds 3^d.
Lean uses `amplify` to do this with integers. Every state is therefore
at most three times the eventual cycle minimum. [Range.narrow](Range.lean)
forces the lap 1,2. The whole orbit stays below or equal to 3, and
3 itself maps to 5. This proves `classify`.

* Mirror 5,7,10 and the +5 cycle 23,37,58,29,46 satisfy (1) with
  constant scale. The terminal cycle argument uses translation +1.
  The mirror cycle through 17 reaches 136 and fails the drop bound.
* For escape, the mirror reverses the correction sign, so (2) fails.
  On paper the same real-envelope exclusion follows with the roles
  reversed. The low segment contains an odd input, since d ≥ 2
  and all halvings would give a drop by at least four, impossible
  when R > 1. Its multiplier is therefore strictly below the nominal
  one. On the high segment the relative loss is at most d/(3m)
  by multiplying factors at least 1−1/(3m). The slope approximations
  approach from the other side. This extension is informal.
* For fixed positive odd translation b the same escape argument on
  paper uses x+b for forward growth and a cubic floor multiplied by b.
  It supplies no b = 1 separation for escape. For 5x+1 the bound
  based on (3/2)^12 ≤ 2^9 fails with 5/2, so the distinct-word
  step does not transfer as stated.

## Literature boundary

[López and Stoll, preprint, Theorem 1](https://arxiv.org/pdf/2101.12747)
claim a broader restriction on odd density. The inference from
(15) and (16) to aperiodicity of the 2-adic limit is unclear to me.
Prefix compatibility alone cannot imply it. For r = 2/3 and
α = √2, take s_n = −r^n(⌊α/r^n⌋−2) for n ≥ 2. These rationals
have odd denominators and vanish modulo 2^n, while
2r^n ≤ s_n+α < 3r^n. They decrease to an irrational real limit
and converge 2-adically to zero. This example tests only the general
inference, not the special Collatz series. The preprint is not an
input to the checked argument.
