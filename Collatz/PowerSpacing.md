# Two-sided power spacing and the cost of staying below a height

[PowerSpacing.lean](../optional/sieve/Sieve/PowerSpacing.lean) works in
Std. Write y_i for the ordinary shortcut trajectory from n>0. A drop
means y_i > 3 y_j at some i ≤ j. Distinctness always includes both
ends of the window.

## Checked results

* `concrete` says that if T ≥ 2,726,334 and the states through T are
  distinct, then either a drop occurs by T or y_T ≥ 2^61. This uses
  [Range.gaps](Branch.lean) and has no external estimate as a premise.
* More generally, suppose D ≥ 1 and for all 0 ≤ a ≤ i < k the powers
  X = 3^(a+1) and Y = 2^(i+2) satisfy

      min(X,Y) ≤ D |X−Y|.

  This is `Spacing k D`. For 4·2^r ≤ 2^k, `drop_or_height` gives the
  same conclusion with threshold 2^r and time

      L(r,k,D) = r · 3D · (3k+2).

  The concrete choice is r=61, k=63, D=78. The two strict alternatives
  in `Range.gaps` cover exponents through 64 and imply this D by
  integer arithmetic. No optimality is intended.

### From spacing to growth

`surplus` assumes a floor m>0 with 4m ≤ 2^k, confinement through
3k+2 in [m,3m+R] and distinctness through 2k+2. Then m ≤ DR.
The case R>m is immediate. Otherwise take two values H>3L by time
2k+1 using `Range.separation`. Their images x=T(L), y=T(H)
satisfy 3m+1 ≤ 2x < 2y ≤ 3m+R, by parity, confinement and freshness.

At the first parity split i of x,y, let a count preceding odd steps
and put N=2^(i+1), A=3^a. Then N ≤ 2(y−x) ≤ R−1 by divisibility,
so i<k. Confinement at the two next images and `Range.sandwich` give

    9Am ≤ 2N(3m+R),     2Nm ≤ A(3m+R+N).

These are the finite split inequalities of [#61](https://github.com/AnarchoSystems/Collatz/pull/61).
The module proves them locally using `Range.split_at` on main.
With X=3A, Y=2N, the first inequality for X>Y gives
3(X−Y)m ≤ YR. For Y>X the second gives (Y−X)m ≤ 2AR.
The powers differ by parity. Either way 3|X−Y|m ≤ 2 min(X,Y) R.
This proves the claimed gain. Both directions of spacing matter,
whereas [Ratio.LogBound](Ratio.lean) addresses only the positive
power-of-two excess.

Now assume no drop through T. From floor m at time s until T, any
later value y_i with s+3k+2 ≤ i ≤ T gives a ceiling 3y_i on the
block starting at s. Apply the gain with R=3y_i−3m. Thus the
floor advances by at least ceil(m/(3D)) in 3k+2 steps.
`doubling` uses at most 3D blocks to double m with 8m ≤ 2^k,
so the bit condition remains valid at every intermediate floor
below 2m. `growth` doubles from 1 through 2^r with the same k,D.
This is a finite statement and needs no assumption about the future
after T.

## Application of an external theorem on paper

[Lagarias, Ternary expansions of powers of 2, Lemma 2.2(i), equation (2.4)](https://doi.org/10.1112/jlms/jdn080)
gives, for every integer p and every integer q ≥ 1,

    |log₃ 2 − p/q| ≥ 1 / (1200 q^(13.3+1)).

The [author's paper, pp. 571–572](https://deepblue.lib.umich.edu/bitstream/handle/2027.42/135390/jlms0562.pdf?sequence=1)
derives this via Simons and de Weger, Lemma 12, from Rhin's
linear forms estimate. This input and the real asymptotics below
are outside Lean.

Take p=a+1, q=i+2 ≤ k+1. Multiplication by q log 3, using natural
logarithms, gives

    1/(1200 (k+1)^13.3) ≤ |log X − log Y| ≤ |X−Y|/min(X,Y).

The first inequality uses log 3 > 1, the second log(1+u) ≤ u.
Thus D=ceil(1200 (k+1)^13.3) suffices. With k=r+2 the time is
O(r^15.3). Replacing the exponent 13.3 by a smaller valid uniform
exponent improves the time power by the same amount.

**Escape.** Either drops occur arbitrarily late or a fixed suffix
has no drops. In the latter case the checked inequality on the
suffix, with r a sufficiently small constant times t^(10/153)
rounded down, implies

    log y_t ≥ c t^(10/153)

for some c>0 and all sufficiently large t. This weak stretched
exponential lower bound still permits escape.

**Frequency on finite segments.** A distinct segment with all
values below 2^r contains at least floor((T+1)/(L+1)) disjoint
drops, where T counts its steps, L=L(r,r+2,D), and a drop here
is an interval witnessing the strict inequality. Partition its
states into disjoint consecutive blocks of L+1 states and apply
the finite result to each. In particular any escape with maximum
below 2^r up to T must pay this many drops. A bound on the final
value alone would not justify the disjoint count. These estimates
give no contradiction for a trajectory with repeated large drops.

**Cycles.** The time bound applies to each distinct portion of a
simple lap. A whole repeated cycle fails freshness. In particular
a simple cycle entirely below 2^r with period at least L+1 must
have a drop, already implied for ordinary nontrivial cycles by
[the global range theorem](RANGE.md) when viewed around the lap.
There is no exclusion of large-range cycles here.

**Controls.** The mirror from 5 has period 3, and its cycle from
17 has period 11 with a drop from 136 to 17. The +5 cycles from 5
and 23 have periods 2 and 5. All fail freshness in the concrete
window. The spacing theorem itself is common to the maps. The
ordinary ordering uses 2T(L)=3L+1 ≤ H from H>3L. For +5 that
inequality need not follow, and for the mirror the lower margin
3m+1 fails. The signed translation also changes the affine error.
These observations limit the proof's transfer, without asserting
a counterexample to the finite statement for either control.
