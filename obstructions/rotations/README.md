# Rotations into a common prefix (C2)

**Attempted inference.** Every rotation of a hypothetical b=1 cycle is
an integral return. Rotate a long common cyclic substring of two distinct
rotations into a prefix p. Apply C1 (`Exclusion.divides`) to the
differing blocks u, u' to get D | C_u − C_u' and hence D ≤ |C_u − C_u'|,
then bound the block corrections by their odd positions.

**Result (checked in Lean, [Rotations.lean](Rotations.lean)).**
`prefix_identity` shows D(x − x') = 2^|p|·b·(C_u − C_u') for the two
starts. `prefix_equiv` shows that for odd D, D | b(C_u − C_u') holds iff
2^|p| | x − x'. The second statement is the elementary fact that equal
parity prefixes of length h force congruent starts mod 2^h. The size
estimates also coincide: by the identity, D ≤ b|C_u − C_u'| is the same
inequality as |x − x'| ≥ 2^|p|. Any bound on the block corrections is
just a bound on the starts.

**Where it stops.** C1 adds no information beyond the prefix congruence,
so the route reduces to bounding how far two cycle points with a common
parity prefix of length h can differ. It still needs a long common
cyclic substring, which random words do not have (logarithmic length).
Such a premise would have to come from dynamics. The identity is pure
algebra in b. The same computation over the integers works for b = −1
(the 3x−1 mirror cycles through 5 and 17) as for the cycle through 1, so
it cannot separate them. The Lean statement covers odd b ≥ 1 only.
