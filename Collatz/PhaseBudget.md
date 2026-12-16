# How often must a large cycle leave a narrow interval?

Informal proof, 16 December 2026. All periods and counts use shortcut
steps. Consider any sequence of distinct simple positive ordinary cycles
with least periods t tending to infinity. Write m for the minimum,
M for the maximum. Assume [LogBound](Ratio.lean), used only to get
m ≤ t^16 as in [Frequency](RANGE.md#A-positive-fraction-of-the-lap).
There is no assertion that such a sequence exists.

For fixed 3 ≤ R < 3^(17/16) let p be any subsequential limit of the
fraction of states strictly above Rm. Put d = log₃(R/3). Then

    (1−p)/16 ≤ d + (1−d) H₂(min(1/2, p/(1−d))).             (1)

Here H₂ is binary entropy in bits. In particular liminf M/m ≥
3^(17/16) ≈ 3.21322645. Some conservative eventual lower bounds follow.

| R | fraction above Rm |
| --- | --- |
| 3 | > 1/138 |
| 3.005 | > 1/142 |
| 3.1 | > 1/297 |
| 3.15 | > 1/589 |
| 3.2 | > 1/3515 |
| 3.21 | > 1/17000 |

These are asymptotic. The earlier checked 1/1432 at 3.005 applies
also to small periods under the same external input. The table has
[exact rational checks](../scripts/phase_budget.py).

## Lower bound from distinct starts

Choose a uniform lap position, with state X and first k parity bits W.
For k = ceil(16 log₂ t + log₂ R) + 1, starts ≤ Rm are determined by W.
Indeed equal words force the difference divisible by 2^k by subtracting
the affine equations. There are (1−p_t)t low starts where p_t is the
actual high fraction. Conditioning on the low/high flag gives

    H(W) ≥ (1−p_t) log₂((1−p_t)t).

Use zero for an empty class. More generally the same bound works with
any N distinct low starts, replacing the right side by (N/t) log₂ N
whenever the selected starts lie in a common interval of width < 2^k.
This part also works for a finite sample from an escape.

## Upper bound from the two possible images

Let z = log₃(X/m), α = log₃ 2. At each step the log coordinate becomes

    z' = z − α + parity + error,     0 ≤ error ≤ 1/m.

The minima tend to infinity since finitely many starts produce only
finitely many cycles. The distribution of z modulo one tends to uniform.
Indeed stationarity implies each fixed nonzero Fourier coefficient
differs from itself times exp(−2πi n α) by at most 2π|n|/m.
Irrationality kills each such limiting coefficient. Trigonometric
approximation then gives convergence on arcs, including their endpoints.

Fix ε > 0 small. Split W into pieces of fixed length L. At the start
of each, reveal z modulo **two** to circular accuracy ε at cost
ceil(log₂(2/ε+1)) bits. Given earlier parities in the piece, predict
the current log by omitting errors. Its accuracy modulo two is ≤ 2ε
for m ≥ L/ε. The two predicted next logs differ by one on that circle.
A low output must have its predicted point in [−2ε,1+d+2ε] modulo two.

If both predictions fit, spend one bit. This event is known from the
side information and past. It requires the actual next phase modulo
one to lie in [−4ε,d+4ε] modulo one, by intersecting the enlarged arc
with its unit shift and allowing the prediction error. Its probability
is at most d+8ε+o(1) by stationarity. Otherwise predict the unique
fitting bit, breaking a no-fit tie arbitrarily. A mistake requires a
high output, even if the input itself was high.

For clarity, let a be the mean probability of the two-fit event over
the k positions. The entropy chain rule and concavity give an upper
bound per bit, apart from the side information, of

    a + (1−a) H₂(min(1/2,p_t/(1−a))).

Indeed the mean mass of mistakes outside the event is ≤ p_t.
The expression is nondecreasing in a (on the uncapped part its
derivative is 1+log₂(1−p_t/(1−a)) ≥ 0). At a=1 use one.
First take t large along the subsequence, then L large to remove
the side cost per bit, then ε small. This proves (1). The argument
uses only fixed length tracking even if k/m is large.

## Predictors and limits

A second consequence of the lower bound is useful for adversarial
tests. For any deterministic prediction of each parity from the
previous l bits, with l=o(k), the start advice costs at most l bits.
The error bits reconstruct W given that advice, so H(W) ≤ l+k H₂(e)
by stationarity, with e the lap error rate. The rule can be chosen
separately for every lap. Thus under confinement M ≤ C m for any
fixed C, every such prediction and its complement have limiting
lower error at least H₂ inverse of 1/16 on [0,1/2]. Without confinement
replace 1/16 by (1−p)/16 as above. This also covers a finite state
predictor whose initial state costs o(k) bits and whose errors are
measured on a consistent cyclic run.

The mirror and +5 cycles are finite and supply no asymptotic test.
The phase calculation survives fixed odd translation b with absolute
error O(|b|/m), but the upper bound on the minimum needs separate
justification. A varying b can invalidate that bound. On escape
there is no uniform lap measure or period bound here. The argument
allows arbitrarily broad cycles and supplies no Collatz proof.
