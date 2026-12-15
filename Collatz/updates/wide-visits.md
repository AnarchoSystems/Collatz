# How often must a cycle exceed 3.12 times its minimum?

15 December 2026. In a simple nontrivial positive shortcut cycle let H
count states above 3.12 times its minimum m. [WideVisits](../WideVisits.lean)
proves **t ≤ 2000 H** for periods t ≤ 2^257 in Std (finite_frequency).
For arbitrary periods frequency uses [LogBound](../Ratio.lean).
This is an average over the lap. It gives no maximum waiting time.
The earlier [frequency theorem](../Frequency.lean) gives a larger
fraction at the lower threshold 3.005.

Start with the [19-step code](range-tenth.md) and flag each odd step
whose output exceeds 3.12m. At a first parity disagreement the flags
can agree only if the odd output is within the cap. This restores the
original decoding argument even if earlier states exceeded the cap.
[SparseBits](../SparseBits.lean) sends z to z + floor(z/1024) by default
and to 1025z + 1024 on a flag. The default skips exactly the residue
1024 modulo 1025. Tracking z+1 charges ten bits per flag plus at most
one bit per 703 steps, rounded up over the whole word.

For m ≤ 2^(19q+6) at most P = 242·2^(q+ceil(q/37)+10r) distinct starts
below or at the cap with future floor m have at most r flags in 19q
steps. Summing over shifts on a cycle gives

    (r+1)t ≤ (r+1)P + (r+1+19q)H.

Four finite ranges use r = 0 and q = 2, 4, 9, 42. For short periods
the [ratio theorem](../RangeTenth.lean) supplies H ≥ 1. The widest
power bracket uses 258 rounds at denominator 2^640. Beyond the finite
range, LogBound gives m ≤ t^16, allowing r = floor(q/100) and 32P ≤ t.

The same sign and correction restrictions as in the 19-step code
apply. The mirror can expand ratios, and +5 changes the correction
and has small cycles outside the verified floor argument. On escape
the population estimate survives, but cyclic shift accounting fails.
Can bounded drops turn the population estimate into a growth rate?
[Rotation coding](rotation-strip.md) gives a paper answer for drops
bounded by a factor 4, and raises the cycle threshold to 5m for
periods up to 2^257 (reported computation).
