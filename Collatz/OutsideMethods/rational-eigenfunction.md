# Rule out a rational branchwise constant cofactor

Date: 2026-12-16. Status: informal paper argument; not kernel-checked.

Motivation: Barreira and Valls, [Cofactor rank and algebraic limit cycles](https://arxiv.org/abs/2612.19172), listed 15 December 2026. Their setting is polynomial vector fields; here is a separate discrete analogue.

**Paper lemma.** Suppose b≠0 and a nonzero rational function R over C satisfies R(x/2)=a R(x), R((3x+b)/2)=c R(x), with a,c nonzero constants. Then R is constant. Indeed its finite divisor is stable under doubling by the first relation: every nonzero finite zero or pole would generate infinitely many. Thus R(x)=Kx^m for integer m. If m differs from 0, the odd-branch relation has a zero or pole at −b/3 whereas the right side does not. Contradiction. Relations assumed only on all sufficiently large integers of the corresponding parity also imply rational identities by infinitely many zeros of their difference.

This excludes exact multiplicative coboundaries with constant branch weights in this class. Polynomial cofactor relations, nonconstant weights and state-dependent potentials remain possible. Mirror and +5 fail the same way. Not a claim that the vector-field theorem applies to Collatz.
