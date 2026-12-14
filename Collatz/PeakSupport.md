# Prime support before a high point

[PeakSupport.lean](../optional/sieve/Sieve/PeakSupport.lean) connects
[R26](MOVING.md#dyadic-prime-count) with [parity factors](FACTORS.md).
All the Lean statements here use actual orbit values and no abc input.
The asymptotic deductions and controls below are informal.

## A window ending high

For a positive start y let N = 2^k and M = run y N. Then
`incoming_count` gives

    M ≥ 4^N and M ≥ y  ⇒  N ≤ 4(k+2)r,

where r counts distinct primes in positions 0 through N−1. The endpoint
does not contribute to r. M need not dominate intermediate values.

Why look backwards? Starting at 4^N gives N successive halving inputs
with only one prime between them. Ending at a high point that matches
or exceeds the start instead forces at least N/2 odd inputs. Indeed,
if s inputs are odd, `cost_steps` gives 2^N M ≤ 2^(2s)y. Also every
input is at least M/2^N since each step can at most double. Its square
is therefore at least M.

Let P be the product of the odd inputs. The R26 dyadic product lemma
`volume` and 3^(kN) ≤ M^k now give

    M^s ≤ P² ≤ (3^(kN) · 2^N y)^(2r) ≤ M^((k+2)·2r).

Comparing exponents gives the claim. This switches the height test
from the start to the end of the segment. R26's comparison of the
endpoints is still essential.

## From peaks to parity blocks

For a positive start x write r(t) for the number of primes in the
first t states, indices 0 through t−1. A prime is counted just once
regardless of multiplicity or position. Suppose one of the states
is at least 2^h, h ≥ 2. Then `peak_bits` gives

    h ≤ 16 (⌊log₂ h⌋ + 2) r(t)

under either of two boundary conditions.

* **Return.** If run x t = x, place a maximum after N complete laps
  so its preceding N inputs exist. All their primes occur in the
  original lap by periodicity. This is the only use of closure
  (`peak_cycle`). Primitivity is unnecessary here.
* **Prefix.** It suffices that x ≤ 2^⌊h/2⌋. More precisely
  `peak_prefix` works if some state reaches both 4^N and 2^N x.
  A prefix maximum must then occur at index at least N by the doubling
  bound. This proof includes nonperiodic prefixes. Dropping the initial
  condition entirely would allow the first state alone to be a huge
  power of two.

In both cases choose the largest dyadic N ≤ ⌊h/2⌋. Then 4^N ≤ 2^h,
h < 4N and k ≤ ⌊log₂ h⌋. Apply the incoming estimate and include its
prime set in the lap or prefix.

If the displayed bound fails, all t states are below 2^h. Equal
length-h parity words force their starting values to coincide modulo
2^h, hence to be equal. Thus for t distinct states **either the
prime bound holds or all t length-h words differ**
(`prime_or_blocks`). The words may extend beyond the prefix. The
corollaries `cycle_complexity` and `escape_complexity` express the
second alternative as `Factors.Many x h t` for a fresh lap and an
escaping orbit respectively.

There are only 2^h binary words of length h. Therefore a fresh lap
with t distinct states and 2^h < t cannot realize the second
alternative: two phases have the same length-h parity block. Taking
h = floor(log_2(t-1)) (for t large enough) gives the unconditional
pigeonhole consequence

    r(t) >= h / (16 (floor(log_2 h)+2)) = Omega(log t / log log t).

This is weaker than the linear-in-log(t) cycle-minimum counts in R23
and their unconditional refinements R25/R26, and much weaker than R27
when a long odd run is present. Its different value is that it is
driven by parity-word repetition and a high point, rather than a high
minimum or a long odd run.

## What changes at the scale of a lap?

Suppose the number p(h) of length-h words along an orbit is at most
Ch with a fixed positive integer C. Put h = ⌊(t−1)/C⌋. Then p(h) < t.
For least periods t tending to infinity in such a family, or for
sufficiently long prefixes of a fixed escape, the bound forces
r(t) = Ω(t/log t). The escape statement requires the complexity
condition at the chosen scales and eventually meets the starting
condition because x is fixed. Conversely, if r(t) = o(t/log t)
along such a sequence, for every fixed C the first t blocks at this
scale must eventually all differ.

R26 applied at a cycle minimum has N = O(log t) by the minimum bound
in [the assessment](ASSESSMENT.md#cycle-scope-of-the-window-prime-counts).
That restriction on a minimum does not bound the maximum. Repetition
supplies a large maximum here. The earlier conditional
[deficit argument](FACTORS.md#one-repeated-word-forces-a-strongly-contracting-segment)
instead forces a contraction. This proof gives no contraction estimate.
Neither a prime-rich cycle nor high-complexity escape is excluded.
As in [#12](https://github.com/AnarchoSystems/Collatz/pull/12), the
mirror and +5 controls below show that these unsigned size, gcd and
parity-complexity constraints do not yet isolate the sign and
translation of the ordinary +1 map.

## Controls

For odd translation b the common divisor of two odd inputs divides
b times the ordinary offset for their parity word. Thus for b = −1
the same absolute gap bound holds, and for b = 5 it holds when the
start is coprime to 5 (coprimality persists). The mirror still has
step ≤ 2x. For +5 this inequality can fail at 1 and 3. In an incoming
window with N ≥ 2 and M ≥ 4^N all inputs must exceed 4 for +5.
Indeed after the last input at most 4 the next value is at most 7,
so M ≤ 7·2^(N−1) < 4^N. The cost estimate therefore also applies
there. The prefix argument from a small initial value needs separate
care for +5. The parity congruence uses only that the odd multiplier
is odd and the translation is fixed. These checks do not separate +1
from the adversarial maps.

For N in {2,4,8,16}, take starts y ≥ 5 coprime to b in
[4^N−256,4^N+255]. Iterate the shortcut map N times and retain
M ≥ max(y,4^N). Direct integer checks gave the following window counts.

| b | y below 4^N | y at or above 4^N |
|---|---:|---:|
| +1 | 109 | 222 |
| −1 | 117 | 209 |
| +5 | 94 | 165 |

For each window the checks were 2s ≥ N, every input squared ≥ M,
gcd ≤ 3^gap on odd pairs, both product comparisons through the
dyadic volume bound, and N ≤ 4(k+2)r.

## Does insisting on a rise repair the abstract gcd argument?

No, even with growth ratios uniformly close to 3/2. Here is an
informal strengthening of [the construction in #13](https://github.com/AnarchoSystems/Collatz/pull/13)
for the incoming-window question. The proof is included independently.

For arbitrarily large dyadic N there are strictly increasing odd integers
z₀,…,z_N coprime to 6 such that

    z₀ < 4^N ≤ z_N,
    zᵢ = (1+o(1)) · 3^N (3/2)^i     uniformly in i,
    gcd(zᵢ,zⱼ) ≤ 2^(j−i)           for i < j,

with only O(N/log N) primes in the entire list. Thus even a rise
at every step and an asymptotically correct real multiplier leave room
for the logarithmic loss. This concerns size and gcd data alone.

**Layout.** Take R = 2^l for a sufficiently large integer l, B = R²,
H = R · 2^⌊log₂ l⌋ and N = BH. Write i = aB+c, 0 ≤ c < B,
including the last point (H,0). Choose a prime B < q < 2B by
Bertrand's postulate. In each row parity separately assign a distinct
prime to each affine line of slope s = 1,…,16R and intercept u modulo q.
For slope zero assign a *pair* of primes to each column and parity.
All primes are distinct across labels and lie in (B²,B³]. This uses
at most 32Rq+4B = O(N/log N) primes.

**Close pairs.** The 2B pairs p < p′ can be chosen with

    1+B^(−1/3) ≤ p′/p ≤ 1+1/log B.

Indeed there are at least a constant times B³/log B primes in the
stated range. To see this put m = B³. Each prime contributes at most
m to the central binomial coefficient (each factorial valuation
level contributes at most one), so m^π(m) ≥ 2^m/(m+1). Discarding
the integers through B² still leaves the asserted order as a lower
bound. Partition (B²,B³] into O(log² B) intervals of multiplicative
width at most 1+1/log B. One interval holds at least a constant times
B³/log³ B primes. Pair the bottom 2B with the top 2B in that interval.
Each difference eventually exceeds B^(8/3), by counting intervening
integers. This gives the lower ratio as well. There are ample unused
primes for the other slopes.

**Filling the target.** At (a,c), each nonzero slope supplies the
prime on intercept c−sa modulo q for that parity. Allow its highest
power at most 2^(Bw), where w = gcd(⌊a/2⌋−s,R). This power exceeds
2^(Bw/2) since doubling its exponent exceeds the cap. In each R slopes
the weights sum to R(1+l/2), by counting each 2^j with multiplicity
R/2^(j+1) for j < l and R once. Thus the product available has binary
logarithm greater than 8BR + 4BRl ≥ 4N. This exceeds the logarithm
of every target Tᵢ = 3^N(3/2)^i.

Starting from one, multiply in slope order, one prime at a time,
stopping just before exceeding Tᵢ/2^√B. Call the product A. Then
L = Tᵢ/A lies between 2^√B and B³ · 2^√B. For the column pair
choose m with p^m ≤ L < p^(m+1). We have m at least a constant
times √B/log B, so m log(p′/p) grows faster than log p. Hence
(p′)^m > L for sufficiently large B. Take the last term at most L
in the list p^m, p^(m−1)p′, …, (p′)^m and multiply A by that term.
The result lies in (Tᵢ/(1+1/log B),Tᵢ]. The column contribution
is below 2^B. In particular the sequence eventually rises strictly,
each ratio is below 2, and the final height exceeds 4^N.

**Why all pairs work.** Distinct columns in a row share no label.
Different row parities have disjoint pools. For a < a′ of the same
parity at most one slope is shared since H < q and 16R < q.
For a nonzero shared slope, the smaller weight divides both weights,
which are powers of two, so it divides (a′−a)/2. For slope zero the
entire column contribution costs at most 2^B. Either way the binary
logarithm of the gcd is at most B(a′−a)/2 ≤ j−i.

The construction does not impose the exact correction
2zᵢ₊₁−3zᵢ = 1. In a true all-odd run that identity forces a common
divisor at gap d to divide 3^d−2^d, independently of position.
This is exactly the additional information exploited by
[the odd-run argument](MOVING.md#prime-powers-in-an-odd-run).
The model also lacks the exact mirror and +5 corrections.

**Finite check of the layout.** As a separate small test use R = 4,
B = 1024, H = 8, q = 1031, N = 8192. The larger width here allows a
finite test of tuning. Index primes starting at 7 with index zero.
Pair the 2048 primes starting at index 30000 in order with the 2048
starting at index 39461 (the first prime above 1.35 times prime
30000). Use index (a mod 2)B+c in the list of pairs. For slope s
and least nonnegative intercept u use prime index
41509 + ((a mod 2)·64+s−1)q+u. Replace √B by 990 in the stopping
rule and round T down at each step starting from 3^N. In this example
use the largest term at most L even if the whole list fits.

All 8193 terms were strictly increasing and within a factor 1.49 of
their rounded targets, and the final height exceeded 4^N. Grouping by
prime and multiplying the smaller powers on each shared pair gave
102772 pairs with nontrivial gcd. All passed the gap bound. The 21388
primes used here exceed the number of terms. The saving is asymptotic.
