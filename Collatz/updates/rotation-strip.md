# How far must the shortcut orbit travel above its floor?

15 December 2026. **Paper arguments and reproducible finite computation.
No Lean certificate.** Let T halve an even input and send an odd input
to (3x+1)/2. Write m and M for the minimum and maximum of a nontrivial
positive cycle and t for its least shortcut period.

* **Finite result.** For t ≤ 2^257, the calculation below gives M > 5m.
  It includes its own small-minimum search. No conjectural logarithm
  estimate or external verification limit is used.
* **Asymptotic result.** For sufficiently large t, more than 1/1200 of
  the lap lies above 3.2m using Lagarias's published bound. Taking
  Chudnovsky's recent rational logarithm quotient theorem as an external
  input gives more than 1/150 above 4m and liminf M/m ≥ 3^(4/3)
  along any sequence of cycles with t tending to infinity. The latter
  input gives no explicit cutoff here.
* **Escape.** An injective orbit either has arbitrarily late drops by a
  factor greater than 4, or eventually exceeds i^3.8 at every time i.
  This part needs no logarithmic approximation estimate.

The common idea sharpens [range coding](range-tenth.md) by counting
possible integer lifts of an irrational rotation. The frequency argument
allows sparse exceptions as in [WideVisits](wide-visits.md).

## Two elementary constraints

Write α = log₃ 2. At any starting cut x let y_i = T^i(x) and a_i be
the number of odd steps before i. Then

    log₃(y_i/m) = log₃(x/m) + a_i − iα + E_i,

where E_i sums log₃(1+1/(3y_j)) over earlier odd inputs. If all
inputs are ≥ m, then 0 ≤ E_i ≤ i/(3m ln 3). Closure gives

    0 < α − a_t/t < 1/(3m).                                      (1)

Also a word of n parity bits fixes x modulo 2^n. Indeed the difference
of two endpoints with that word is 3^(a_n) times the initial difference
divided by 2^n.

## Searching just the narrow itineraries

Suppose M ≤ 5m. Check 2 ≤ m < 65536 directly. For each such m its
trajectory falls below m within 2048 steps (tested with a guard that
the input before each step is below 2^124). Now take m ≥ 65536.
For the first 71 steps starting **at the minimum**, we must have

    999/1000 ≤ 3^(a_i)/2^i ≤ 5.

The upper bound uses positivity. For the lower bound divide out the
product of the correction factors, whose reciprocal is at least
1 − i/(3m) by the exponential bound. The following recurrence counts
only this small part of the binary tree. At depth i the triple holds
the residue r in [0,2^i), its image y after i steps, and A = 3^(a_i).
The other lift changes y by A by the shared-word identity.

    Start at depth 0 with (0,0,1).
    From depth i < 71, for each b in {0,1}:
        w = y + b A
        B = A if w even, else 3 A
        if 999·2^(i+1) ≤ 1000 B and B ≤ 5·2^(i+1):
            visit depth i+1 with (r + b·2^i, T(w), B)
    At depth 71, for r ≥ 65536:
        iterate from r for up to 512 steps, stopping on first exit
        from the closed interval [r,5r].

There were 576 nodes at depth 24 and 764411904 leaves. All leaves
were tested, 501265602 exited below and 263146302 above. The latest
first exit was step 121. In unsigned 128-bit arithmetic there is room
since A ≤ 5·2^i and the affine correction bound gives
y ≤ A r/2^i + (3/2)^i ≤ 5·2^i + (3/2)^i. The exit test stops immediately on leaving the
interval. Thus m < 2^71 is excluded and equality is even.

A second local implementation enumerated parity choices directly.
It updated the affine numerator A·x+C to A·x+C for an even step or
3A·x+3C+2^i for an odd step, using the same slope test. At length 71
it recovered the residue as −C/A modulo 2^71. All counts and the
latest exit time agreed. This cross-check shares the mathematical
reduction with the first search.

## Larger minima by exact word counts

Take H = ceil(log₂ m) ≥ 72, K = 10^9. For words of length n ≤ 547
put u_i = 2^i / 3^(a_i) including u_0 = 1. Every starting phase x
on a narrow lap satisfies

    (1−1/K) m max u_i ≤ x ≤ 5m min u_i.                         (2)

This follows from the same reciprocal bound since 547/(3m) < 1/K.
The ratio of largest to smallest u is at most 5K/(K−1).

**72 ≤ H ≤ 94.** Use n = H−3. For each word with nonempty interval
(2), let U = max u_i and V = min u_i. Its starts lie in a single
residue class, so their count is at most

    1 + floor(8 (5V − (1−1/K) U)).

Sum this over words to obtain B_H. The following integer recurrence
makes the calculation short. Keep multiplicities, adding them when
keys coincide. The scale Q = 3^91 clears every denominator.

    Initially the only key (a,A,B) is (0,Q,Q), of multiplicity 1.
    For depth i from 1 through 91, replace each key as follows:
        for j in {a,a+1}:
            z = 2^i 3^(91−j)
            c = max(A,z), d = min(B,z)
            retain (j,c,d) if (K−1)c ≤ 5Kd
    At depth n sum the last display for the word counts
    with U = A/Q and V = B/Q, weighted by multiplicities.

**95 ≤ H ≤ 545.** Use n = H+2. The interval [m,5m] has length
4m < 2^n since m is not a power of two. Each word now pays at most
one start. Anchor a word at the unique cut where u_i is smallest.
On either side of the anchor each ratio to that minimum is between
1 and 5K/(K−1). Count the right and left arms separately.

    For each direction begin at (p,q) = (1,1) with count 1.
    Each step takes each pair to two new pairs, for a in {1,3}:
        right (2p, aq), left (ap, 2q)
    Keep (p',q') only if q' ≤ p' and (K−1)p' ≤ 5Kq'.
    Add counts on coincidence. Record total counts R_i and L_i
    after each length i through 547, including R_0 = L_0 = 1.

Then B_H = sum over i = 0,...,n of L_i R_(n−i) bounds t, counting
all possible anchor locations. These are counts of parity paths, so
different orders leading to the same pair must retain their multiplicity.

## The rational certificate

For each H through 545 use N = min(B_H,2^257). For H ≥ 546 just use
H = 546 and N = 2^257. In each case find adjacent fractions a/b and
c/d bracketing α with b,d ≤ N < b+d and bc−ad = 1. No fraction with
denominator ≤ N lies strictly between them. Consequently (1) is
impossible if

    F = 3·2^(H−1) (α_lo − a/b) > 1.

Here are reproducible details of the exact rational comparisons. For
s = 2,3 put x = (s−1)/(s+1). Bound ln s below by the sum of
2x^(2j+1)/(2j+1) for 0 ≤ j < 400 and above by adding
2x^801/(801(1−x²)). Divide opposite endpoints for α_lo, α_hi.

    Set A/B = 0/1, C/D = 1/0, u = α_lo.
    While B + floor(u) D ≤ N:
        j = floor(u)
        simultaneously replace (A,B,C,D) by (C,D,A+jC,B+jD)
        u = 1/(u−j)
    j = floor((N−B)/D)
    sort C/D and (A+jC)/(B+jD) as a/b < c/d
    check a/b < α_lo ≤ α_hi < c/d, bc−ad = 1, b,d ≤ N < b+d
    check F > 1 by cross multiplication

All bracket checks passed. The smallest F in each group was as follows
(decimals rounded down).

| H range | Minimizing H | N there | Lower bound for F |
|---|---:|---:|---:|
| 72–94 | 78 | 262149457960 | 1.701 |
| 95–545 | 100 | 734422496182272 | 3.378 |
| ≥546 | 546 used | 2^257 | 10^10 |

This concludes the finite exclusion. An independent implementation or
formal certificate would be useful, especially for the small-height search.

## Asymptotic frequency from the rotation

Take 3 < R < 9 and put w = log₃(R/3). Let ρ be the fraction of a
least lap strictly above Rm. Suppose along growing least periods

    log₂ m ≤ (D+o(1)) log₂ t.

Then, with h the binary entropy function in bits,

    (1−ρ)/D ≤ w + h(ρ) + ρ + o(1).                              (3)

Here m tends to infinity since each possible minimum fixes its orbit.
Choose n = ceil(log₂(Rm)) + 1 and a uniformly random starting cut.
Flag each of the next n outputs above Rm. The entropy of this flag
vector is at most n h(ρ) by subadditivity and stationarity.

Record whether the starting input is low (≤ Rm). For a low start
record the bin of log₃(x/m) on a mesh of width 1/n. This costs
O(log n) bits. At any unflagged output i, a_i must be an integer
placing the logarithm in [0,1+w]. With the bin uncertainty and the
error E_i, the possible a_i lie in an interval of length at most

    1 + w + 1/n + n/(3m ln 3).

There are at most two choices for large m. The two-choice indices
are contained in visits of iα modulo 1 to a bin-dependent arc of
length w+o(1). Their number is at most (w+o(1))n uniformly in the
bin, by equidistribution of the irrational rotation (approximate all
arcs from outside by a fixed fine grid, then refine). Spend one bit
at each such unflagged index. At a flagged output spend one bit for
the actual preceding parity. Thus from a_0 = 0 the record determines
all parities and hence the low start, since 2^n > Rm. No payload is
needed for a high start.

The variable that identifies the initial cut if low and returns one
dummy symbol otherwise has entropy at least (1−ρ) log₂ t. Conditional
on the initial marker, flags and bin, payload length is bounded by the
number of flags plus (w+o(1))n. Its expectation is at most
(ρ+w+o(1))n. The entropy bound now gives (3).

By (1), any upper bound D on the irrationality exponent of α gives
the required height estimate. In particular:

* [Lagarias, Lemma 2.2(i)](https://doi.org/10.1112/jlms/jdn080)
  gives D = 14.3. At R = 3.2 and ρ = 1/1200, the right side without
  o(1) is below 0.06931 and the left side exceeds 0.06987.
* [Chudnovsky, Theorem 11.1](https://arxiv.org/pdf/2610.28079#page=35)
  states D = 3 for the quotient of logarithms of multiplicatively
  independent positive rationals, explicitly including 2 and 3.
  The preprint reports Lean verification of this endpoint. I have
  not replayed it. At R = 4 and ρ = 1/150 the right side is below
  0.32631 and the left exceeds 0.33111.

Smaller ρ only widens both gaps. Taking ρ = 0 gives the limiting
range barrier 3^(1+1/D) for each input D. The two-logarithm linear
form exponent 2 corresponds to quotient exponent 3, not 2. These
asymptotic results do not fill any gap between a finite computation
and an unspecified large-period threshold.

## Escape and controls

For distinct inputs confined throughout a segment to [m,Rm], the
same low-start code without flags bounds its length by m^(w+o(1)).
Indeed only the last n inputs can lack a full future word there.
This argument needs no cycle closure.

Suppose an injective orbit has a suffix on which y_i ≤ 4y_j whenever
i ≤ j. At each time s on it take the minimum m of the remaining tail.
With R = 4.001, all states from s through any later j satisfying
y_j ≤ (R/4)m lie in [m,Rm]. Thus after at most O(m^0.263) steps
the tail minimum increases by a factor at least R/4, since
log₃(R/3) < 0.263. Tail minima tend to infinity by injectivity.
Summing the geometric costs up to a given floor gives i = O(y_i^0.263)
on the suffix, so eventually y_i > i^3.8. Otherwise drops by a
factor greater than four occur arbitrarily late. This is compatible
with both fast escape and repeated large excursions.

The mirror reverses (1) and the side of the correction in (2).
Its lap through 5 has minimum 5, maximum 10 and two odd steps out of three.
For +5, the lap through 19 has maximum 76 and three odd steps out of five.
The correction bound acquires a factor five and the small-minimum
search fails. The ordinary 1,2 lap is excluded. The rotation entropy
itself survives either fixed translation at large heights, so it
cannot by itself settle cycles or escape.
