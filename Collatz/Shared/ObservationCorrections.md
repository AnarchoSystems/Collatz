# Corrections between observations of one parity word

Shared foundation for [prime-cover](../updates/prime-cover.md),
[rank-sparsifier](../updates/rank-sparsifier.md) and
[prime-sieve](../updates/prime-sieve.md).

Let T be the shortcut map, y_i = T^i(x) and b_i the parity of y_i.
Observe either z_i = y_i (actual values) or z_i = 2y_i+1 (shifted values). Then

    2 z_(i+1) = 3^(b_i) z_i + a_i,

with a_i = b_i for actual values and a_i = 1 for shifted values. Call i
eligible when a_i = 1. For i < j with i eligible,

    2^(j−i) z_j = 3^u z_i + C_ij,    0 < C_ij ≤ 3^(j−i) − 2^(j−i),

where u = b_i + ... + b_(j−1). C starts at 0 and at distance h becomes
3^b C + 2^h a. Thus C_ij depends only on the intervening bits, and
gcd(z_i,z_j) | C_ij (compare `Collatz.Moving.window_gcd`). For p ≥ 5 the
affine coefficient is invertible mod p^e. Hence within one word, p^e | z_i
fixes one residue of the first observation mod p^e. Two cuts sharing that
residue force p^e | C_ij.

Controls: for actual values the mirror negates the corrections and +5
multiplies them by 5. Absolute values then give bounds of the same order.
The positivity of shifted corrections uses the exact +1 kick.
