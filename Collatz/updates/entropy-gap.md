# A strict counting gap below the entropy of critical ergodic laws

**Paper proof (PR #188), ineffective.** No Lean. The submission's finite
checks (chunk subtractions, triangular bit identities for q = 1, −1, 5,
and laws mod 4 in eighths) were not reproduced here.

Logs are binary, T is the shortcut map, λ = log 3 and α = 1/λ. Let ν be a
stationary ergodic binary process with mean α and entropy rate h > 0. Then
h ≤ H₂(α) < 1.

## Statement

There are δ = δ(ν) > 0 and a neighbourhood U₀ of ν, defined by finitely
many word frequencies, with the following property. For all large n, any
interval of 2^n consecutive positive integers contains at most

    2^((h−δ)n)                                                     (1)

starts whose empirical parity law over the first 2n steps (overlapping
words) lies in U₀. Counting the first n bits alone gives exponent h, up to
o(1) losses.

**Orbit consequence.** Take N consecutive distinct positive inputs, such
as escape prefixes or least laps, whose empirical laws tend to ν. There
is κ = κ(ν) > 0 such that only o(N) inputs are ≤ N^(1/h+κ). So the
threshold D = 1/h of [mixed-numerals](mixed-numerals.md) statement 2
(binary case from PR #171, not in the reviewed context) is not attained
by a positive fraction. Also, if the limit is ergodic with unspecified
mean, a positive fraction under any polynomial ceiling already forces
mean α. The segment between the first and last such dates has length
Ω(N), log displacement O(log N) and correction sum O(log N) by
distinctness and the harmonic sum.

The method adapts Weaver, rStation paper 28, §§7.2–7.5 (manuscript),
which gives a power saving against the ambient exponent H₂(α). Here the
target exponent h may be much smaller. Conditional copies replace
independent chunks. A two-bit entropy gain detects randomness even when
every one-bit conditional probability is 0, 1/2 or 1.

## 1. Saturation

If (1) fails, take n → ∞ with neighbourhoods shrinking to ν and the saving
tending to 0. Sample uniformly from sets of ≥ 2^(hn−o(n)) starts. By
extremality of ν, the empirical laws tend to ν on every subinterval of
length ≥ cn (both complementary limits are stationary). So odd counts on
length-j subintervals are αj + o(n), and a fixed macroscopic substring of
length l has entropy ≤ hl + o(n) (condition each bit on k past bits, use
concavity, then let k → ∞).

The first n parities fix x in the interval. Put m = floor(n/4) and write
them as PXY, with |X| = |Y| = m. Let E be P together with the odd counts of
X and Y. Then H(E) ≤ h(n−2m) + o(n), and

    H(X|E,Y) = hm + o(n),   H(Y|E) = hm + o(n),   I(X;Y|E) = o(n).   (2)

Put p = ceil((1+ε)m) with fixed small ε, and Z = T^n(x) mod 2^p. Since Z is
fixed by the next p parities, H(Z) ≤ hp + o(n).

## 2. Endpoint decoding

Use [SUnitSeparation](../Shared/SUnitSeparation.md). The interval
counts give C(W) ≤ 2^(m+o(n)) for both chunks, so |D| ≤ 2^(m+o(n)). Also
λr ≥ 3n/4 + o(n) > p. Separation therefore forces D = 0, and given E:

* with X fixed, Z determines Y (also using triangularity);
* for two rows with the same Y, Z − Z' mod 2^p determines C(X) − C(X'),
  without knowing Y.

## 3. Two-bit gain

Draw X' from the law of X given (E,Y), independently, and put
Q = (C(X) − C(X')) mod 2^m. The claim is

    H(Q|E,Y) ≥ (h + g₀)m + o(n),    g₀ = g₀(ν) > 0.                 (3)

**Local fact.** For laws u, v on Z/4, let
G(u,v) = H(u − v) − (H(u)+H(v))/2 ≥ 0. Equality forces u to be uniform on a
coset of a subgroup. So f(u) = min_v G(u,v) is continuous and positive
off the uniform coset laws. Let U be ν's law of the next two bits given
the infinite past, and F(U) the minimum of f over the triangular
permutations: optionally flip bit 1, and optionally flip bit 2 as a
function of bit 1. Then c = E F(U) > 0. Otherwise every conditional pair
law would be a point mass, a fair pair with fixed low bit, or uniform.
Then the fair/forced indicator could never fall from 1 to 0, and
ergodicity would give h ∈ {0, 1}.

The average of E F(U_j) over positions converges to c. This uses
convergence of k-past laws, (2), Pinsker and martingale convergence.
Now chain-rule Q in 2-bit blocks from the low end, conditioning on both
earlier prefixes (which fix the borrow). Each block gains F(U_j).
Averaging the two block phases gives (3) with g₀ = c/2.

## 4. Contradiction

Given E, the pair (Z, Z') fixes Q, and with X and X' it fixes Y. So

    2H(Z) ≥ H(Q|E,Y) + H(Y|E,X,X') ≥ (2h + g₀)m + o(n),

using I(Y;X,X'|E) ≤ 2I(Y;X|E). This is impossible when 2hε < g₀. For the
orbit consequence take n = ceil((1/h+κ) log N) with (h−δ)(1/h+κ) < 1.
All but o(N) dates have their next 2n bits in U₀, because limit points of
the date laws are stationary with barycentre ν. Ergodicity forces
concentration at ν. Then apply (1) and distinctness.

## Controls and open questions

* **Mirror and +5.** The correction gets a fixed odd factor, so
  triangularity is preserved. Both pass, and no map is separated.
* **Cycles and escape.** Only population statements. A single start is
  not controlled. An escape need not spend positive time below any
  polynomial ceiling. Nothing is excluded.
* **Open.** An effective δ(ν). Whether the gap is uniform over ν in a
  compact family. For an explicit exponent without ergodicity, see
  [interval-compression](interval-compression.md).
