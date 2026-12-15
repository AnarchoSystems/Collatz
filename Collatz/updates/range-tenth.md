# How narrow can a nontrivial cycle be?

15 December 2026. Write m and M for the minimum and maximum of a
positive shortcut cycle. [RangeTenth.lean](../RangeTenth.lean) raises
the [3.005 bound](../RANGE.md#the-range-exceeds-3005-times-the-minimum)
to **25 M > 78 m**, or M/m > 3.12.

* The Std theorem finite_ratio proves this unconditionally for every
  nontrivial cycle with shortcut period at most 2^55. It excludes
  narrow cycles only.
* For arbitrary periods the theorem ratio has the same explicit
  [LogBound](../Ratio.lean) hypothesis as the earlier result. No
  transcendence estimate is assumed in the finite part.

## Coding the branch choices

[RangeCode.lean](../RangeCode.lean) trades some compression for width.
If M ≤ 3.12 m and m ≥ 65536, two states within a factor 181/180 can
disagree in parity only when both lie in [1.9889m,2.0916m]. An even
input is at least 2m. An odd input is below 2.08m. As long as parities
agree the ratio stays within the factor. The correction bound and a
kernel check of the powers through 18 steps preclude two visits to
the displayed interval in 19 consecutive inputs.

Use the [earlier bin function](../Branch.lean), now with 242 bins.
In each 19-step block record one bit indicating an odd visit to the
interval. At a first disagreement the two bits would differ. Equal
bins also imply absolute separation below m/90. Consequently, if
m ≤ 2^(19q+6), equal codes give a difference divisible by 2^(19q)
and smaller than that modulus. A simple lap has t ≤ 242·2^q.

## Closing the finite interval

[PowerBracket.lean](../PowerBracket.lean) bounds 2^p/3^q by fixed-point
intervals. Each pair of binary exponent digits i,j squares the interval
and scales it by 2^i/3^j, rounding the endpoints outwards. For

    p = 206745572560704147,  q = 130441933147714940,
    B = 2^60,                T = 2^55,

58 rounds at denominator 2^192 certify

    1 + 1/B < 2^p/3^q ≤ 1 + 1/(2T).

The [rational gap lemma](../Frequency.lean) and cycle correction then
give 3m < T(2Bp+1) for t ≤ T. The code at q = 9 (here q counts blocks)
forces t ≤ 123904. The earlier finite_min gives m ≤ 2^65, so four
blocks force t ≤ 3872. A second bracket for p = 24727, q = 15601,
B = 55000, T = 4000 gives m ≤ 2^44. Two blocks force t ≤ 968.
The earlier finite_gap now gives 3m < 96800000, so one block forces
t ≤ 484, impossible by [no_short_cycles](../Core.lean).

Above 2^55 the coding bound forces m > t^16, whereas LogBound gives
m ≤ t^16. The finite code does not give a contradiction for unbounded
escape. The mirror reverses the correction and can expand the ratio
of two odd inputs. Its cycles through 5 and 17 also miss the floor.
The +5 lap through 19 misses the floor, and scaling that translation
requires changing the correction estimate. The positive cycle through
1 is explicitly excluded. Can sparse visits above 3.12m be counted
without spending a second bit in every 19-step block?
