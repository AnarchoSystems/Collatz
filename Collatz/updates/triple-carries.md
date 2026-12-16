# Induction on sums of triple-boundary states

16 December 2026. Informal proof and [finite checks](../../scripts/triple_carries.py).
This continues [the expanding blocks experiment](../OutsideMethods/expanding-blocks.md).
The unrestricted conjecture remains open.

## A pointwise restriction

Let a positive shortcut orbit have every aligned triple in {110,101}.
Write x_i for the state at time 3i. For every h from 1 to 7, all sums
of h of the x_i, allowing repetitions and ignoring order, are distinct
for distinct multisets of indices. In additive terminology the set is B_h.
This is a necessary condition on a hypothetical infinite orbit of this
type. No originality claim is made.

**Proof.** Each x_i is odd. With u_i=(x_i+5)/2, direct composition gives

    8 u_(i+1) = 9 u_i + e_i,   e_i in {0,1},

in the order 110,101. In particular u increases strictly. The same
transformation preserves equality of sums with the same number of terms.
Suppose two different h-term index multisets give equal sums. Advance
all the indices by one. Eight times the new difference is the difference
of the two digit sums. Its absolute value is at most h < 8, hence it
vanishes. Induction gives equality at every future shift and equal digit
sums at each shift.

Cancel common indices and translate the least remaining index to zero.
With c_j the signed multiplicities, the tail digits satisfy

    c_0 e_i + ... + c_d e_(i+d) = 0

for all i from the original least index onwards, with c_d nonzero.
Here d≥1. Each d-bit window determines its successor, so among the first
2^d+1 such windows a repetition forces identical infinite tails. For
two equal digit tails the integer state difference is divisible by 8^k
for every k, by iterating the recurrence and using gcd(9,8)=1. Thus the
two states are equal, contradicting strict increase. This proves the claim.

**Finite version.** If the largest index in a proposed equality is J
and all states through index J+2^d+k exist with the indicated recurrence,
the same reasoning gives two equal length-k digit windows starting at
distinct indices at most J+2^d. Indeed the recurrence determines each
next digit while available, so the first repeated d-window extends
through at least k letters (for k≤d no extension is needed).
The two starts must differ by at least 8^k. A bound
(u_0+1)(9/8)^(J+2^d) < 8^k therefore rules out the equality, since
u_i+1 ≤ (u_0+1)(9/8)^i. This is most useful for small span d.

**Limit.** Seven-term sums of N states only force polynomial growth
in N, compatible with exponential growth. The missing step is to force
an equality or extend the carry argument to growing h. The single-step
induction breaks at eight even on positive inputs. Eight copies of 15
sum to seven copies of 16 plus 8. Their next sums are 136 and 135.
These inputs are separately admissible for one step. This does not
refute B_8 for a single infinite orbit.

## Exact guards and wider alphabet

For one triple starting at odd x, the two-digit criterion requires
an odd endpoint too. With v=(x+5)/2 the criterion is
(-v mod 8) in {0,1}. Indeed 9x+5 or 9x+7 must be divisible by 8,
and the transformed recurrence requires the endpoint odd. Conversely
either allowed digit fixes the original parity word by its unique
residue modulo 8 and gives an odd endpoint. At x=1 the word 101
ends at 2, showing why the guard matters for finite searches.

Allow all triples with two odd departures. Their corrections for
110,101,011 are 5,7,10. With u=x+3 the recurrence now has digits
2,4,7 respectively, determined by -u modulo 8, and no endpoint guard.
Both models iterate ceil(9u/8) until an inadmissible digit. Thus
[Conjecture 1.6 of the rational-base paper](https://arxiv.org/html/2510.11723v2)
at p=9,q=8,k=1 would exclude both infinite patterns. It is an open
input here. The wider alphabet fails the digit-sum test already at h=2
since 2+4 and 7+7 differ by eight.

## Independent checks and adversaries

The script lifts residues x modulo 8^j by adding k·8^j for 0≤k<8.
This adds k·9^j to the state after j steps, so each desired next
digit picks exactly one lift. Descendants cannot lower a nonnegative
representative, permitting pruning. The minima in the transformed
coordinate are 13048928917811781688 at depth 32 for the binary model
with odd final boundary, and 409930084 at depth 20 for the wider model.
The respective ordinary starts are 26097857835623563371 and 409930081.
The minima do not establish divergence. At fixed depth m the binary
residue set has h-fold sumset size (h+1)^m for h≤7. Indeed independent
column sums 0 through h are realizable, and the first different
column separates the sums modulo the next power of eight.

For odd translation b the binary change becomes (x+5b)/2 and the
digit is b times a bit. Dividing the congruence by the unit b mod 8
preserves the carry argument. The contradiction needs distinct states.
The mirror triples from 5 and 7 return to themselves, so that premise
fails. For +5 the pair 5,10 alternates at triple boundaries and fails
the odd-boundary guard. More generally, matching b=1 modulo any fixed
odd q alone cannot exclude cycles. Choose t>2 with 2^t=4 mod q and
b=2^t−3. From 1 the first step reaches 2^(t−1) then halves back to
1 in total period t. This tests congruence-only reasoning, without
claiming those cycles belong to the binary family.

The Python checks passed for 10,000 ordinary starts, 4,096 starts per
translation in {−1,1,5}, 50 odd moduli, and residue sumsets through
depth four. No Lean verification. No cycle or general escape exclusion.
