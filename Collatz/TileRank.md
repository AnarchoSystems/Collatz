# Parity matches at arbitrary shifts of coded primitive substitutions

**Paper theorem, no Lean verification.** Fix odd integers a≥3 and b.
Halve even inputs and send odd y to (ay+b)/2. Read parity before
each step and require positive integer states throughout the match.
Let w be the binary letter-to-letter coding of a one-sided fixed
word of a primitive length-L substitution on r≥2 letters, L≥2.
Here primitive means that some power sends each letter to a word
containing all letters. Each letter contributes exactly one bit.
Assume w is not ultimately periodic. Let ρ be its frequency of ones.
Put δ=ρ log₂ a−1 and assume

    (r−1) δ < 1.                                                   (1)

For every x≥1, the length of a match from x with **any** shift
of w is at most C(1+log₂ x), with C effective from a,b, the
substitution, its initial letter and the coding. Equivalently
this bounds matches against arbitrary factors of w. For b=1
the order is sharp even if the shift is fixed. Any h prescribed
bits are realized by a start in [1,2^h]. Inductively each prefix
fixes one residue class modulo 2^h, starting with the empty
prefix. Its two lifts give opposite next bits since the h-step
slope has odd numerator over 2^h.

For r=2 condition (1) holds at every density for a=3. For a=5
or 7 it asks for ρ<log_a 4. The extra room over the crude
three-tile height estimate in [#77](https://github.com/AnarchoSystems/Collatz/pull/77)
comes from using the observed density and cancelling arbitrarily
many successive corrections. The number of rounds is fixed before
the tile length is chosen.

## A finite divisibility lemma

Let k≥1, r≥2, N=(r−1)k+2. Read N+k−1 letters e_i from an
r-letter alphabet. For 0≤i≤N+k−2 let integer states satisfy

    D X_(i+1) = g h(e_i) X_i + C(e_i),

where D=2^n, g and h(e) are positive odd integers, h(e)≤H
and C(e) can be any signed integer. There exists a nonzero
integer vector q of length N, independent of X and C, with

    max |q_j| ≤ B = (N−1)! H^(k N (N−1)),
    D^k divides S₀ = Σ_(j=0)^(N−1) q_j X_j.

**Proof.** Write P_(j,t) for the product of h(e_(j+u)) over
0≤u<t, including P_(j,0)=1. Impose Σ q_j=0. For each
0≤t<k and all but one letter e impose

    Σ_(j with e_(j+t)=e) q_j / P_(j,t) = 0.

The omitted equation follows at every t. Indeed the total
Σ q_j/P_(j,t) vanishes initially. If all classes vanish, dividing
each class sum by its own h(e) and adding gives the vanishing
total for t+1. This induction explains the saving of one row
per round even with unequal slopes.

There are N−1 rows. Clearing each by the product of its N
denominators gives integer entries bounded by H^(k N). If the
rank is d, take d independent rows and d columns with nonzero
minor, then add any other column. Their signed maximal minors
give a kernel vector by determinant expansion with a duplicated
row. Extend by zero on the other columns. The original minor
gives a nonzero entry, the independent rows span, and the
permutation expansion bounds every entry by B.

Set S_t=Σ q_j X_(j+t)/P_(j,t). Multiplying the recurrence
by q_j/P_(j,t+1) and summing gives D S_(t+1)=g S_t. Indeed
the correction for each letter is its class sum times C(e)/h(e).
Thus D^k S_k=g^k S₀. All denominators of S_k are odd and S₀
is integral. Clearing them proves the divisibility.

**Finite obstruction.** If X₀,…,X_(N−1) are positive, strictly
ordered by size with consecutive ratios of larger to smaller
exceeding N B, and N B max X_j < D^k, no such segment exists.
The largest state with nonzero coefficient dominates the other
terms in absolute value, giving 0<|S₀|<D^k. This test needs
neither a substitution nor a prescribed order of the sizes.

## From tiles to parity matches

Let τ be the substitution and π the coding. A tile at level m
is π(τ^m(e)), of length n=L^m. Two elementary uniform estimates
will be useful.

1. The proportion of ones in every tile tends effectively to a
   common rational ρ. Indeed form the row-stochastic matrix P
   counting letters in each image divided by L. The vector of
   tile proportions is P^m applied to the coding vector. Some
   P^u has all entries ≥ε>0 by primitivity. Removing the same
   mass ε in each column from each row shows that the range
   contracts by a factor at most 1−rε every u steps. The minima
   increase weakly and the maxima decrease weakly. Applying this
   to coordinate vectors shows that the rows converge to a
   common probability vector, stationary by taking limits.
   Every stationary probability vector must equal this limit,
   so it is obtained by rational linear equations (uniqueness
   even among signed solutions of mass one follows by the same
   limit). This proves the assertion. Any fragment of length
   ℓ≤n anywhere in the word has ρℓ+o(n) ones uniformly. Split
   it into level floor(m/2) tiles plus two end pieces of total
   length at most 2 L^floor(m/2). Multiply the smaller scale's
   maximum proportion error by n and add this end bound.
2. There is a computable U such that every Un consecutive bits
   contain every length-n factor. Compute legal adjacent letter
   pairs by starting with the pairs internal to images and closing
   under taking the boundary pair of the images of a legal pair.
   All letters occur by primitivity, and every pair appears in
   some finite iterate of the initial letter since these exhaust
   the fixed word. This proves both inclusions. Choose h so the
   h-th iterate of the initial letter contains all pairs. Every
   (h+u)-th iterate contains this iterate. Every length-n factor
   is contained in the coding of two adjacent level-m tiles,
   hence in every level-(m+h+u) tile. Take U=2 L^(h+u).
   There are more than n factors of length n. Otherwise the
   factor count, starting at one for length zero and never
   decreasing, must be unchanged at some step through n. Then
   each factor at that shorter length has a unique right
   extension and the finite set of factors evolves
   deterministically, implying ultimate periodicity. Thus no
   Un-bit segment has period ≤n.

Choose k large enough that N max(0,δ)<k, possible by (1).
Skip f bits, 0≤f<n, to the first aligned tile boundary at or
after the target shift. Suppose we have a match of at least
(N+k+U+1)n bits. Take N+k−1 whole tiles starting at this
boundary and denote their successive input states by X_i,
including the final output as X_(N+k−1). Within the skipped
fragment and within each tile individually the inputs are
distinct. Otherwise determinism makes the final Un matched
bits periodic with period ≤n, contradicting estimate 2.

For each of those pieces of length ℓ the base-two logarithm
of output divided by input is

    (# ones) log₂ a − ℓ + Σ_(odd inputs y) log₂(1+b/(ay))
      = δ ℓ + o(n).

Indeed each summand is bounded absolutely by K/y on positive
steps, by the logarithm estimate for |b|/(ay)≤1/2 and direct
inspection of the finitely many smaller y with ay+b>0.
Distinct positive inputs bound the total error by K(1+ln n).
Estimate 1 controls the count, independently of the shift.

Composition over a tile with v ones gives slope numerator a^v
and an integer correction determined by the letter. Factor
out g=a^(minimum v) over the r letters. Then H=a^(max v−min v)
satisfies log₂ H=o(n), so log₂(N B)=o(n) for fixed k and r.
Because ρ is rational and a is odd, δ cannot be zero. Thus
each full tile has log ratio of the same sign and magnitude
at least |δ|n/2 eventually. The first N states are monotone
and separated by more than the required factor N B once
log₂(N B)<|δ|n/2. The dominant term has the last nonzero
index for positive drift and the first for negative drift. Also

    log₂(N B max X_j) ≤ log₂ x + N max(0,δ)n + o(n),

using f<n and at most N−1 complete tiles. For γ=k−N max(0,δ)>0,
choose a fixed scale threshold making the last error less than
γn/2 and the separation strict. All errors above have explicit
bounds from geometric contraction, the two end pieces and the
harmonic sum, so this threshold is effective. Take the first
power n above that threshold and above 2 log₂(x)/γ. The finite
obstruction rules out the assumed match. Consecutive powers
have ratio L, proving the claimed linear bound in bit length.

## Examples and scope

Consider the following two substitutions, each starting at 0.

* A sends 0 to 011 and 1 to 101, with identity coding. Here
  ρ=2/3. For a=5, k=3 and N=5 work since 5^10<2^24.
* B sends 0 to 0120, 1 to 1200 and 2 to 2010. Code 0 by 0
  and both other letters by 1. Here ρ=1/2. Even for a=7,
  k=5 and N=12 work since 7^6<2^17.

Each image contains every letter. Both outputs satisfy w_(Li)=w_i
and have constant last column. An eventual period divisible by L
can be divided by L by sampling the first column. Any remaining
period coprime to L forces an eventually constant output by
sampling the last column in all residue classes of that period.
Every tile contains both bits, so this is impossible.

**Finite checks.** Entries give maximum match length and first
attaining start over 1≤x≤4096 and all shifts. A for (7,1) lies
outside (1).

| (a,b) | A | B |
| --- | --- | --- |
| (3,1) | 16 at 3918 | 22 at 418 |
| (3,−1) | 17 at 3861 | 17 at 3119 |
| (3,5) | 15 at 3813 | 22 at 2090 |
| (5,1) | 15 at 71 | 18 at 2910 |
| (7,1) | 16 at 1973 | 17 at 2978 |

To reproduce, expand each legal pair by four levels for A or
three for B, then code. Collect all n-bit windows with offsets
0 through n−1. This gives 161 words at n=81 and 293 at n=64,
respectively. For each start extend parity until it leaves the
prefix set of that dictionary. All searches stopped before n.
These checks are independent of the asymptotic proof.

**Escape.** An escaping orbit cannot eventually have this itinerary.
There is no reason here that an arbitrary escaping orbit must
admit such a description. Failing (1) proves no existence result.
The logarithmic error estimate works for the mirror and +5 as
well as the ordinary map. There is no separation by sign here.

**Cycles.** The finite bound applies even to accidental matches
on periodic orbits, including the mirror cycle through 5 and
the +5 cycle through 23. Their periodic itineraries cannot
themselves meet the hypothesis on w. No cycle length bound follows.

**Comparison.** This strengthens the primitive binary part of
[#76](https://github.com/AnarchoSystems/Collatz/issues/76)
by removing the shift cost and permits larger coded alphabets
under (1). Its recurrence argument for factors uses primitivity.
The earlier binary argument still covers nonprimitive cases.
The five-block dichotomy in [#78](https://github.com/AnarchoSystems/Collatz/issues/78)
uses weaker separation assumptions and gives a specific equality
or collision. The kernel vector here need not yield either.
For the distinction between qualitative automatic-sequence claims
and a finite bound see the [literature comparison in #77](https://github.com/AnarchoSystems/Collatz/pull/77).
No priority claim is intended.
