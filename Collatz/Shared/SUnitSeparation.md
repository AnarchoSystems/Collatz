# Chunk corrections and S-unit separation

Shared foundation for [entropy-gap](../updates/entropy-gap.md) (#188),
[interval-compression](../updates/interval-compression.md) (#189) and
[unequal-islands](../updates/unequal-islands.md) (#187). Logs are
binary, λ = log 3, T is the shortcut map and A_j counts the odd steps
before j. For a fixed odd translation q, every correction below is
multiplied by q.

## Chunk corrections

For a word W of length m with a ones,

    2^m T^m(u) = 3^a u + C(W),

where a one at position j (counted from zero) contributes 2^j · 3^(number of
later ones). |C(W)| ≤ |q|(3^m − 2^m). **Triangularity:** at fixed a,
C(W) mod 2^m is injective on the allowed words. Bit j of C equals bit j
of W, possibly complemented as a function of the earlier bits and of a.
Equivalently C ≡ −3^a u mod 2^m. Compare
[ObservationCorrections](ObservationCorrections.md).

## Chunk-difference identity

Let two starts u, u' share every parity outside a chunk W that starts at
l, inside a horizon of n steps. Put V = n − l, let r be the odd count through
the end of W and b the odd count after W. Then

    2^V (T^n u − T^n u')/3^b = 3^r (u − u')/2^l + C(W) − C(W'),

and both quotients are integers, by the common prefix and suffix.

## Evertse's theorem

Evertse, *On sums of S-units and linear recurrences*, Compositio Math. 53
(1984), Corollary 1, p. 227. Fix a finite prime set S ∋ 2, 3 and a
dimension. Let R(z) be |z| with all primes of S removed. Every primitive
integer zero sum with no vanishing proper subsum and maximum H satisfies

    Π R(x_i) ≫_ε H^(1−ε)     for every ε > 0.

This is a published theorem, not the manuscript small-sum estimate in
[DistinctCorrections](DistinctCorrections.md).

## Separation of correction differences

Take two pairs as above, with equal endpoint differences mod 2^p. Their
fixed chunks may differ. Let D be the difference of their correction
differences. Then

    D = 2^(V+p) a − 3^r c,     |c| ≤ 2 · 2^V

for integers a and c, where the bound on c uses only the interval length.
If D ≠ 0 and a, c ≠ 0, divide by the gcd to obtain a primitive
three-term sum. Its S-free product is ≤ 2H|D|/2^p, so Evertse gives
|D| ≥ 2^(p − ηn) for any fixed η > 0 and large n. The degenerate cases
give |D| ≥ min(2^p, 3^r). Hence distinct correction differences are
separated by 2^(min(p, λr) − ηn). The bound depends only on differences
of starts, so it is uniform in the location of the interval. This is the
two-coordinate separation (M12) of Weaver, rStation paper 28
(manuscript).

## Controls

The translations −1 and +5 multiply C by a fixed odd factor. This
preserves triangularity and costs O(1) bits. No step tests the sign.
