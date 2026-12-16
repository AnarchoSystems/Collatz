# Residue branching on a single trajectory

Paper proof, 16 December 2026. Binary logs throughout. This combines
the small-state counting argument in [entropy windows](../updates/entropy-windows.md)
with [fixed-weight correction injectivity](splice-syndrome.md).
All probabilities here sample actual dates, with no randomized steps.

## Statement

Take N consecutive distinct positive inputs on the ordinary shortcut
map, for instance a least lap or part of an escape. Suppose at least
δN of them are ≤ N^D, for fixed D ≥ 1 and δ > 0. Take any integer
q → ∞ with log q = o(log N). No coprimality condition is needed.
Choose k by either rule below.

* In general take k = floor(log q / log 3).
* If all sampled inputs are in [m,Rm] with R fixed, one can take
  k = floor(log q). Use only windows ending within the sample.

At a uniform date among the N−k complete starts, write U,V for the
entry and exit residues modulo q, A for the number of odd inputs
in the k steps, C for the correction and W for the parity word.
Let U_odd be the entry reduced modulo the largest odd divisor of q.
Then

    H(V | U,A) ≥ (δ/D − o(1)) k,
    H(C mod q | U_odd,A) ≥ (δ/D − o(1)) k.                       (1)

The first bound still holds with the actual preceding l parity bits
as extra conditioning, l=o(log N), discarding the initial l dates.
The same is true of the second bound. Consequently this also holds
for choices of q depending on the entire sample. The proof needs
no convergence of empirical laws and no ergodicity.

**Example.** Assume [LogBound](../Ratio.lean) and consider growing
ordinary simple cycles with maximum/minimum ≤ R for fixed R. Here
one can use δ=1 and D=16 with a constant multiplier R on the size
ceiling. At some common entry residue and common odd count, actual
windows have at least q^(1/16−o(1)) distinct exit residues. For
example q may be the largest power of 6 below the period's binary
logarithm. Nothing here proves a bounded range for arbitrary cycles.

## Proof

First take n=floor(ceil(log(R_0 N^D+1))/k)+1 with R_0=1 or any
fixed multiplier on the size ceiling. A uniform start among dates
with l past bits and nk steps remaining has an nk-bit parity word
of entropy at least δ log N−O(1)−o(1). Indeed after conditioning on
the flag for a small input, the word identifies each such input
because equal words give congruence modulo 2^(nk). At most l+nk
small starts were discarded.

Reveal the past l bits and initial residue at a cost of at most
l+log q bits. Read the word in n consecutive k-blocks. All earlier
bits are known, but for even q the intermediate residue need not be
computable from those bits and the initial residue. Therefore
transmit the exit residue of **each** block explicitly. For each
block first transmit its odd count (≤ log(k+1) bits of entropy),
then its exit given entry, odd count and past l bits. By the chain
rule the cost is at most the sum of those conditional entropies.
To obtain the word as well use

    C = 2^k y − 3^A x,

where x and y are the input and output. Thus C mod q is determined.
At fixed A the integer C specifies W because −C/3^A modulo 2^k
recovers its input class. In general 0 ≤ C ≤ 3^k−2^k < q by
monotonicity in the bits. In confinement C ≤ k R 2^k, since each
one contributes to C/2^k at most half the multiplier of the suffix
following it, and that multiplier is ≤ R by positivity. This costs
at most log(1+kR) additional bits per block for the quotient.

For the correction bound send C mod q instead of the exit and
retain only the odd part of the entry. This part updates uniquely
by the affine equation since 2 is a unit there. The word is recovered
as before. Conditioning on the full entry in this bound would be
false for q=2^k since that residue already determines W.

For each of the n blocks its shifted sampling interval is contained
in the full admissible start interval and has relative size
1−O(nk/N). By conditioning on membership, the corresponding full
conditional entropy is at least this fraction times that block's
conditional entropy. Summing and dividing by n gives (1), since
nk = D log N + O(k+1), the starting advice is o(log N), and the
per-block overhead is O(log k). Past conditioning can be removed
by the same membership argument and by dropping conditioning.

## Polynomial scale with 31 blocks

In the confined cycle example there is a stronger choice. For every
integer q between 2(R+1)√t and 4(R+1)√t take k=ceil(log q).
With cyclic sampling,

    H(V | U,A) ≥ (log t)/62 − O_R(log log t).

The same holds for C mod q given U,A when q is odd. Indeed transmit
the initial residue, then just 31 blocks by the previous scheme.
The quotient overhead remains O_R(log k) since 2^k ≤ 2q.
The transmitted data determine the start. Two possibilities would
have equal parity words hence initial difference 2^(31k) z and
final difference 3^J z with J the full odd count. Both differences
are divisible by q, forcing q | z by coprimality of the multipliers.
But q 2^(31k) ≥ q^32 > R t^16. For odd q the correction scheme
also recovers both residues. Stationarity gives the same entropy
cost at all 31 cuts. Subtract log q from log t and divide by 31.
Thus some fixed entry and weight have t^(1/62−o(1)) distinct exits.
A predictor of one exit given that information misses on at least
1/31−o(1) of the lap. The same exponents work for R=t^o(1) with the displayed range
of q. Then log q=(1/2+o(1))log t and the overhead per block is
o(log t), replacing the displayed O_R(log log t) loss by o(log t).
This part uses no shattering estimate.

## Consequences for real choices of pairs

For odd q the following works with a fixed **full** entry residue.
For even q use U_odd. Some fixed entry, count and past have
at least 2^((δ/D−o(1))k) distinct corrections modulo q. Select one
actual word for each. For any 0 < ρ < 1/2 with H₂(ρ)<δ/D, there
are floor(ρk) positions on which this family realizes every binary
pattern. Indeed a family shattering no set of size j has size at
most sum_{i<j} binomial(k,i). To see this split by the last bit.
The union of the two prefix families still has no shattered j-set,
and the intersection has no shattered (j−1)-set. Induct using Pascal's
identity, starting with j=1 and k=0. The binomial sum is at most
2^(k H₂(ρ)) for j=floor(ρk), by weighting with Bernoulli(ρ).

Pair these selected positions in order and prescribe 10 or 01 in
each pair. Every orientation occurs in an actual window and one
can select representatives with distinct full corrections modulo q.
The positions need not be adjacent. Even the gap inside a pair can
be bounded by ceil(4/ρ) after discarding at most ρk/4 pairs, since
all within-pair gaps sum to ≤ k. Unselected bits can vary with the
orientation. The [compensation example](../../obstructions/orbit-residue-entropy/)
shows why this last qualification matters.

There is also a frequency statement. A predictor given the permitted
side information that lists at most 2^(βk) possible exits, β<δ/D,
must miss with probability at least

    (δ/D−β)/(log q / k − β) − o(1).

Condition on the miss flag and bound the two entropies by the log
list size and log q. In confinement with D=16 and δ=1, a single
prediction therefore misses on at least 1/16−o(1) of dates.

## Controls

For any fixed odd translation b the argument for the exit bound
loses at most log gcd(b,q) bits per block, since the observed
residues specify bC mod q. In confinement the absolute affine
multiplier of any suffix is ≤ R for positive b. For the mirror,
on a distinct segment the inverse correction factors have product
bounded in terms of R by the harmonic sum over [m,Rm], so the
same O(log k) advice works. The correction bound uses C without b.
Small mirror and +5 cycles cannot serve as growing distinct samples.
Repeated laps violate distinctness. On escape polynomially small
inputs may have density tending to zero. No result here forces them.
