# A larger sieve for repeated parity words

15 December 2026. **Paper proof.** Let the first t inputs y_i of a positive
shortcut trajectory be distinct. Choose any set S of r ≥ 1 primes. Suppose
at least t/q positions, q a fixed positive integer, satisfy one of the
following tests, using the same test throughout.

* y_i is odd and all its prime factors belong to S. Set z_i = y_i.
* All prime factors of z_i = 2y_i+1 belong to S.

Then, uniformly in the initial height and the primes,

    (log t)² = O_q(r log(2r)).                                      (1)

All logs below are binary. This strengthens the divisor count in
[PR 154](https://github.com/AnarchoSystems/Collatz/pull/154). The saving
comes from counting collisions between different starts with the same
word. Even when individual rows permit many divisors, a large family
of such starts must typically have a large LCM across its cuts.

**Cycles.** The product of the step ratios over a lap is one. An odd
step at most doubles, and an even step halves. So at least half the
steps are odd. The prime support of a least lap of length t therefore
has size Ω((log t)² / log log t) as t grows. To invert (1), separate
r ≥ (log t)² and otherwise use log(2r) = O(log log t).

**Escape.** An injective orbit from x has at least t/3 odd inputs
when t ≥ 3 log x, since 1 ≤ y_t ≤ x 2^(2s−t) with s odd steps.
The same lower bound holds for every sufficiently long prefix. Even
sets of primes chosen separately for each prefix, of size little-oh
of this bound, cover only o(t) odd inputs. Both support bounds apply
also to the shifted sequence, which needs no odd-count argument.

## Getting many starts of similar height

The recurrence is 2z_(i+1) = 3^b z_i + a, with b the current parity
of y_i and a equal to b or 1 respectively. At tested cuts a = 1.
For two tested cuts i < j the intervening bits determine

    2^(j−i) z_j = 3^u z_i + C_ij,   0 < C_ij ≤ 3^(j−i) − 2^(j−i),

where u counts the odd steps. Iterate C from zero by replacing it at
distance h by 3^b C + 2^h a. See [Moving](../Moving.lean).
In particular the gcd divides C_ij.

Assume t sufficiently large in terms of q and r < (log t)², since
otherwise (1) is immediate. Set D = 8qr. Partition into consecutive
D-blocks with possibly a shorter last block. Within each block assign
each prime appearing at tested cuts to one such cut maximizing its
valuation. At most r cuts receive a prime. At each remaining tested
cut, every full prime power in z_i divides some incident correction,
so z_i divides the product of those corrections and is ≤ 3^(D²).
Since D ≤ t, we discarded at most 2tr/D = t/(4q) tested cuts.

Repartition into full blocks of length m = floor(log t / (4096 q²)).
At least t/(8qm) full blocks contain at least m/(2q) surviving cuts
each. Indeed the short remainder costs at most m and sparse blocks
cost at most t/(2q). For these dense blocks the first observation Z
is at most 2^m 3^(D²), by working backwards from one survivor.

Group these blocks by their m parity bits, their m-bit survivor mask,
and H = 1 + floor(log Z). There are at most 4^m (m+2D²+1) groups.
One group has M ≥ sqrt(t) members for all sufficiently large t.
Their initial observations Z are distinct. Hence

    1024 q² m ≤ H,    2^(H−1) ≤ Z < 2^H,    M ≥ 2m.

Denote the common set of surviving offsets by I. Write z_i(Z) for
the observation at offset i in this block. Every observation lies
between 2^(H−1−m) and 2^(H+m), since a step changes it by a factor
in [1/2,2].

## Collision estimate

Delete the 3-parts from the observations at I. They are already odd.
The largest deleted log is at most H+m, and every other deleted log
is at most 2m by the pairwise correction bound with a maximizing cut.
Consequently the remaining product P(Z) satisfies

    log P(Z) ≥ |I|(H−1−m) − (H+m) − 2m² ≥ mH/(4q)

for large m. Let L(Z) be the LCM of the same stripped observations.

For each prime power p^e appearing after stripping, each i in I
specifies one root modulo p^e for Z through p^e dividing z_i(Z).
Indeed the affine coefficient is a power of three divided by a power
of two, invertible for p ≥ 5. Group the cuts by this root. Index all
the resulting classes by (p,e,root). For a class let k be its number
of cuts, n the number of our M starts in the residue, and w = log p.
Zero-occupancy classes are harmless. Counting one level at a time gives

    sum_Z log(P(Z)/L(Z)) = sum_classes (k−1)n w.                      (2)

Two different collision budgets control the two factors on the right.

* **Cuts.** Two cuts in a class force p^e to divide their C_ij, by
  substituting the common root in the affine relation modulo p^e.
  At a fixed level the pair can occur in just one class. Thus

      sum (k−1)² w ≤ sum k(k−1) w ≤ 2 sum_{i<j in I} log C_ij ≤ m³.

  The last bound uses sum_{0≤i<j<m}(j−i) = (m³−m)/6.
* **Starts.** Two distinct starts in the same class agree modulo p^e.
  At each level they contribute to at most one class, regardless of
  how many cuts are in it. The diagonal costs exactly sum_Z log L(Z).
  Therefore

      sum n² w ≤ sum_{Z ≠ Z'} log |Z−Z'| + sum_Z log L(Z)
               ≤ M² H + M m(H+m) ≤ 2 M² H,

  with ordered pairs in the first sum. This is the pair-difference
  argument of [Gallagher's larger sieve](https://personal.science.psu.edu/rcv4/597es08/597p01.pdf)
  applied to the root classes at all prime-power levels.

Cauchy–Schwarz in (2) bounds the mean loss by sqrt(2Hm³) ≤ mH/(16q).
At least M/2 starts therefore have log L(Z) ≥ mH/(8q).

## Recovering a start

L(Z) uses at most r primes. Its largest J = ceil(8qr/m) full prime
powers, padding with ones, have product at least 2^H. Indeed if
J < r, take the largest J of r logs padded by zeros and compare
their average with the overall average. Otherwise use the whole LCM.

For each power record its prime in S, its exponent (at most H+m),
and a cut where it divides the observation. Each triple determines
a residue for Z. The moduli are coprime and their product is at least
2^H, so at most one Z in our interval has this record. Hence

    sqrt(t)/2 ≤ M/2 ≤ (1 + r(H+m)m)^J.

Now H ≤ m+2D²+1 is polynomial in log t. Taking logs gives
log t = O_q((1 + r/log t) log log t). Absorb the first term for
large t. This yields r ≫_q (log t)² / log log t and in particular
log r ≫ log log t, proving (1).

## Scope and checks

The December [dynamical S-unit preprint](https://hexagonmath.org/pdf/2612.01670v1)
works with a rational morphism of degree at least two and uses a
recent truncated Vojta input. Its Lemma 4.1 builds a degree d^ℓ−1
basis from ℓ iterates. Here even a long prescribed branch word is
affine. There is no comparable growth in the degree of the iterate.
The argument above uses many different integer representatives of
one affine word and needs no Vojta input.

For actual values the mirror multiplies the corrections by −1 and
+5 by 5. Absolute values give the same order of bound. For +5 replace
the upper step factor by 4 and allow an extra log 5 per pair. These
constant losses leave the proof valid, increasing 4096 if necessary.
For shifted observations the changed odd kick needs a separate analysis.

Finite checks used m in {5,8,11}. With N = 2^m take the distinct
words 0, N−1, floor(N/3), floor(2N/3) and (73j+17) mod N for
0 ≤ j < 24, low bit first. For each word take its realizing residue
x in [0,N) and starts x+(32+i)N for 0 ≤ i < 32. Use all odd cuts
for actual values with translations 1, −1, 5 and 7, and all cuts
for shifted values with translation 1. Across 405 groups the integer
product versions of (2) and both collision estimates before the final
size bounds passed. When the stripped LCM reached 2^H, the largest
powers up to that threshold uniquely identified the start in all
12036 instances. These checks test the identities, not the asymptotics.

No contradiction follows without a conflicting upper bound on the
available primes. How much of the LCM can come from primes occurring
at just one cut in the entire lap?
