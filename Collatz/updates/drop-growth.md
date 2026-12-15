# How fast must a trajectory grow if it avoids drops by a factor above 3.1?

15 December 2026. [DropGrowth](../DropGrowth.lean) gives a finite
answer in Std. Write y_i for the shortcut trajectory. Suppose through
time T all values are distinct and at least 65536, and

    10 y_i ≤ 31 y_j    whenever i ≤ j ≤ T.

Then for every natural q, finite_growth gives

    3,000,000 (2^q − 1) ≤ i ≤ T    implies    y_i ≥ 2^(19q+16).

No condition after T is needed. Thus every escape either has
arbitrarily late drops by a factor greater than 3.1 or has a fixed
suffix satisfying this growth bound for all time (dichotomy).
Taking q maximal for each i gives growth at least of order i^19
on that suffix. The [power spacing argument](../PowerSpacing.md)
gives faster asymptotic growth under the tighter factor 3 and
an external spacing estimate. Neither result excludes escape.

## From exits to higher floors

For 65536 ≤ m ≤ 2^(19q+6), the [code](../RangeCode.lean) forces an
exit above 3.12m in 242·2^q + 19q steps if the floor m persists and
the first 242·2^q + 1 starts are distinct. The finite version of
[decoding](../WideVisits.lean) needs only the observed steps.
Under confinement all exceptional flags vanish, so just the bin
and q bits suffice. This saves the sparse code overhead.

After an upper exit every later value through T exceeds 156m/155.
Thus 155 blocks suffice to double a floor if the code covers the
doubled value. To go from 2^(19q+16) to 2^(19(q+1)+16), use q+2
code bits for each block in 19 doublings. Summing the geometric
time bounds gives the displayed deadline.

For cycles, exit applies on any sufficiently long distinct sample
above the minimum. The growth conclusion cannot be iterated around
a repeated lap. The ordinary finite descent certificate supplies
the floor on escape. The mirror can expand the ratio at a shared
odd step, while +5 changes the correction estimate. Their small
cycles meet neither the distinctness nor the large floor conditions
for long windows. Can recurrent large drops be exploited without
assuming an upper bound on the height?
