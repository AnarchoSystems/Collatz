# A larger sieve for repeated parity words

**Paper proof (PR #155).** No Lean certificate and no external input.
It uses the identities in
[ObservationCorrections](../Shared/ObservationCorrections.md).

## Statement

Let y_0,...,y_(t−1) be distinct positive shortcut states, and let S be
any set of r ≥ 1 primes. Fix one of the following tests: y_i is odd and
S-covered (z_i = y_i), or z_i = 2y_i+1 is S-covered. Suppose at least t/q
positions pass, for a fixed integer q ≥ 1. Then, uniformly in the
initial height and in the primes (logs are binary),

    (log t)² = O_q( r log(2r) ).                                 (1)

This improves the exponent 3/2 of [prime-cover](prime-cover.md). It
saves by counting collisions between different starts with the same
word, rather than by divisor counts of single rows.

* **Cycles.** A least lap has at least t/2 odd steps, so its support has
  Ω((log t)²/log log t) primes. To invert (1), treat r ≥ (log t)²
  separately.
* **Escape.** On an injective orbit from x there are at least t/3 odd
  inputs once t ≥ 3 log x. So every long prefix has the same bound,
  even with sets chosen per prefix. The shifted test needs no odd count.

## Many starts of similar height

Assume r < (log t)² and t large. Put D = 8qr and cut into D-blocks. In
each block assign every prime occurring at tested cuts to one cut of
maximal valuation. At an unassigned tested cut every prime power of z_i
divides an incident correction, so z_i ≤ 3^(D²). At most 2tr/D = t/(4q)
cuts are discarded.

Re-cut into full blocks of length m = floor(log t/(4096q²)). At least
t/(8qm) blocks have ≥ m/(2q) surviving cuts. Each such block has first
observation Z ≤ 2^m 3^(D²). Group these blocks by parity word, survivor
mask and H = 1+floor(log Z): there are ≤ 4^m(m+2D²+1) groups, so some
group has M ≥ sqrt(t) members with distinct Z. Hence

    1024 q² m ≤ H,   2^(H−1) ≤ Z < 2^H,   M ≥ 2m.

Let I be the common surviving offsets and z_i(Z) the affine observation
at offset i. Every observation lies in [2^(H−1−m), 2^(H+m)].

## Collision estimate

Strip 3-parts. The largest stripped log is ≤ H+m and the others are
≤ 2m (pairwise correction bound against a maximizing cut). So the
stripped product P(Z) has log P ≥ |I|(H−1−m) − (H+m) − 2m² ≥ mH/(4q).
Let L(Z) be the LCM of the stripped observations. For each p^e and
i ∈ I, p^e | z_i(Z) fixes one root of Z mod p^e. Group cuts by
(p,e,root). For a class with k cuts, n starts in the residue and
w = log p,

    Σ_Z log(P(Z)/L(Z)) = Σ_classes (k−1) n w.                      (2)

* **Cut pairs.** Two cuts in a class force p^e | C_ij, and at each level
  a pair lies in one class. So Σ(k−1)²w ≤ 2Σ_{i<j} log C_ij ≤ m³.
* **Start pairs.** Two distinct starts in a class agree mod p^e. The
  diagonal contributes Σ_Z log L(Z). So
  Σ n² w ≤ Σ_{Z≠Z'} log|Z−Z'| + Σ_Z log L(Z) ≤ M²H + Mm(H+m) ≤ 2M²H.
  This is Gallagher's larger-sieve pair-difference count over all
  prime-power levels.

Cauchy–Schwarz in (2) bounds the mean loss by sqrt(2Hm³) ≤ mH/(16q).
So at least M/2 starts have log L(Z) ≥ mH/(8q).

## Recovery by CRT

L(Z) involves at most r primes. Its J = ceil(8qr/m) largest full prime
powers have product ≥ 2^H (an averaging argument; if J ≥ r use all of
L). Record each as (prime in S, exponent ≤ H+m, a cut it divides).
Each triple fixes Z modulo that power. The moduli are coprime with
product ≥ 2^H > Z, so the record determines Z. Hence

    sqrt(t)/2 ≤ (1 + r(H+m)m)^J.

Since H ≤ m+2D²+1 is polynomial in log t, this gives
log t = O_q((1 + r/log t) log log t). So r ≫_q (log t)²/log log t, and
log r ≫ log log t, which proves (1).

## Relation to other notes

* The prime case of the [rank version](rank-sparsifier.md) (#160) gives
  the same order of bound but uses an external ℓ₁ sparsifier. Here the
  prime bound is unconditional. The rank and coset generality there
  remains conditional.
* A dynamical S-unit preprint (2612.01670, not replayed here) uses iterates
  of a rational map of degree ≥ 2 and a truncated Vojta input. A fixed
  branch word here is affine, so there is no degree growth. The argument
  needs no Vojta or abc input.

## Controls, checks and limits

For actual values the mirror (corrections ×(−1)) and +5 (×5, step
factor ≤ 4) pass with constant losses. Shifted observations for other
translations need a separate analysis. The submission reports integer
checks of (2) and both collision bounds over 405 word families
(m ∈ {5,8,11}; translations 1, −1, 5, 7 for actual values and 1 for
shifted values). It also reports unique CRT recovery in 12036 instances.
These checks were not reproduced here and test identities only.

Neither cycles nor escape are excluded. Open: an upper bound on the
primes available to a lap or prefix, and how much of L(Z) can come
from primes that occur at only one cut of the whole lap.
