# A fair-digit component on actual integer samples

15 December 2026. **Paper proof.** The question is whether distinct
states of polynomial size must exhibit a definite number of each
binary pattern, even when the states between them are enormous.
The answer below uses a digit window that grows with the sample,
without passing first to a stationary parity law.

Let y_0,...,y_(N−1) be distinct successive positive odd states
with 2^v_i y_(i+1) = 3y_i + b for fixed odd b. Assume O(N)
shortcut steps from first to last, automatic for a prefix of one
escape or one primitive lap. Write B_i for binary length, A for
total length and R for total number of runs. Logs are binary.

* Fix D≥1 and a binary word w of length k. With overlaps allowed,
  for every ε>0 all but o(N) of the indices with y_i ≤ N^D have
  at least (2^(−k)−ε) log N copies of w in their actual numerals.
  In particular all but o(N) of these indices have at least
  (1/2−ε) log N runs, by using 01 and 10. The exception count
  is relative to N, so the assertion is useful for a positive
  density of small states. A finite list of patterns can be used
  simultaneously.
* If A ≤ D N log N, then

      1/(2D) − o(1) ≤ R/A ≤ 2/3 − 1/(6D) + o(1).                (1)

  For example at mean length at most 3 log N the bounds are 1/6
  and 11/18 in the limit. No uniform cap on individual lengths is
  needed. The companion [leading-digit estimate](logarithmic-digits.md)
  gives weaker logarithmic guarantees without this mean bound.

This develops the entropy comparison of
[paper 284, Theorem 5](https://rstation.ai/problems/collatz/papers/284)
using the rigidity mechanism of
[paper 170, Theorems 1–2](https://rstation.ai/problems/collatz/papers/170).
The key for the first claim is that selecting indices can destroy
tripling invariance. Only the ambient sample needs that invariance.

## The ambient measure

Set w_d(y)=(y mod 2^d)/2^d on the circle. Consider either all rows
of common width L=ceil(D log N)+1, or all rows of actual widths B_i
for the second claim. In a row of width l use one unit atom at
each w_d(y_i), 1≤d≤l. Normalize the whole array to mass one.
Both totals are at least (1−o(1))N log N by distinctness.

Every weak limit is doubling and tripling invariant. Doubling
moves down a row with boundary cost O(N) in total. For tripling,

    w_(d−v_i)(y_(i+1)) = 3 w_d(y_i) + b/2^d mod 1,   d>v_i.

The additive errors cost O_b(N) on Lipschitz tests. Matching the
row ranges costs O_b(N+∑v_i)=O_b(N), since adjacent actual
lengths differ by at most v_i+O_b(1). For common widths the two
end rows cost O(L). For actual widths both end lengths are O_b(N)
under the mean bound. Indeed their difference from the minimum
length is ≤ ∑ v_i + O_b(N). This proves invariance in both cases.

By [Rudolph's theorem](https://doi.org/10.1017/S0143385700005629)
in the decomposition of paper 170 the limit is

    a Leb + (1−a) ζ,

where ζ is jointly invariant and has doubling entropy zero.
Entropies here are in bits. Either summand of weight zero may
be omitted.

## Transferring entropy of whole numerals

For the common width choose any subset of at least δN rows for
fixed δ>0 whose numerals fit inside the width. Let ν be any
subsequential weak limit of the renormalized array on this subset.
It is doubling invariant. It is also dominated by 1/δ times an
ambient limit, passing to another subsequence if necessary.
For the actual widths take the entire array and its limit ν.

In both cases h₂(ν) ≥ 1/D, where h₂ is doubling entropy. Here is
the block argument for growing, possibly variable widths. Sample
a row uniformly. Let l be its width, U its binary string padded
to that width and M the number of sampled rows. Then

    log M = H(l,U) ≤ H(l) + H(U | l).

For variable widths H(l) ≤ log(e E l) = O(log log N) by the
geometric entropy bound. For constant widths it vanishes. For
fixed q split U into q-blocks with each of the q possible starting
offsets. By subadditivity given l, summing over offsets charges
each internal q-block once plus at most 2q² boundary bits per
row. By concavity of entropy over lengths and positions,

    q H(U | l) ≤ E l · H(array's q-bit distribution) + 2q².

Here each internal block is read high to low at its corresponding
w_d and extra d<q observations can only increase the right side
after weighting by total width. Thus the array's q-bit entropy
has liminf at least q/D. Merge the two dyadic cells adjacent to
zero to lose at most one bit. This merged partition has null
boundary for ν because no nonzero dyadic rational carries mass
under a doubling-invariant law (iterate the preimages of zero).
Pass to the weak limit, undo the merge and divide by q. Letting
q grow gives the entropy claim by the binary generating partition.

The absolutely continuous part of ν is a constant multiple of
Lebesgue by doubling invariance and ergodicity. The singular part
has entropy zero after normalization. Indeed it is dominated by
a constant times ζ, since ζ is singular (any nonzero absolutely
continuous part would contribute positive entropy). On a finite
partition, domination by C times ζ bounds entropy by C times the
entropy of ζ by concavity, decomposing ζ as a mixture. Both parts
are invariant because doubling preserves absolute continuity and
maps null sets to null sets. By affinity of entropy the Lebesgue
mass in ν is therefore at least 1/D.

## Patterns and the run cap

For the subset assertion, if a positive fraction violates the
bound for w, take exactly these rows. Padding at the high
end contributes only the all-zero word away from O(k) boundary
positions. For a word other than all zeros the lower bound is
immediate from the Lebesgue mass and the open interior of its
dyadic cell. For the all-zero word use the open interval
(0,2^(−k)), restricted first to (2^(−j),2^(−k)) for j>k.
Only j padded positions per row can meet this truncated interval
since w_d ≤ 2^(B_i−d) above the top. Positions d<k cost at most
k further errors per row. The open-set inequality gives at least
(2^(−k)−2^(−j))/D in limiting lower frequency in the array.
Multiply by L/log N and let j grow. This contradicts the choice
of violating rows.

For actual widths, the observable f=1_[1/4,3/4) records changes
of adjacent binary digits. Its integral in the array equals R/A,
since the comparison at d=1 is with zero below the odd units bit.
It has null boundary in the limit. Its Lebesgue mean is 1/2 and
its mean on ζ is between zero and 2/3.

For the last upper bound, if f(x)=f(3x)=1 then necessarily
5/12 ≤ x < 7/12 on [0,1), and hence f(2x)=0. The value 3 of
2f(x)+f(3x) therefore has probability at most that of f(x)=0,
where the sum is at most 1. Its mean is at most 2. Tripling
invariance now gives 3∫f dζ ≤ 2. Mixing with at least 1/D
Lebesgue mass proves (1).

A finite convention check summed f(w_d(z)) for 1≤d≤m on all
65535 pairs 1≤m≤16, z positive odd below 2^m. The sum is the
ordinary run count plus one exactly when the width exceeds
the true length (the extra leading zero run). In (1) the widths
are the actual lengths, without padding.

The mirror and +5 obey these conclusions too. The sign of b
changes only a vanishing boundary error. The cap for ζ uses
only doubling and tripling on the circle.
The bounds do not force descent or give a polynomial mean height
bound on a hypothetical cycle.
