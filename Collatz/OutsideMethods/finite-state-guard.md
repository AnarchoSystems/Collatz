# No finite congruence quotient resolves every future parity guard

Date: 2026-12-16. Status: informal paper argument; not kernel-checked.

Motivation: the max-plus counter-machine construction in [arXiv:2612.22225](https://arxiv.org/abs/2612.22225); compare the repository residue-graph work.

**Paper obstruction.** No fixed integer modulus M makes the shortcut map T_b a well-defined deterministic self-map on residue classes while resolving parity on every state. If M is odd, residue classes contain both parities. If M is even, choose positive multiples n and n+M that are even. Their first steps differ by M/2, not a multiple of M. More strongly, write M=2^s u with odd u. Take n a positive multiple of 2^{s+1}; n+M has valuation s, and both inputs take exactly the same even branches for s steps, after which their parities differ.

This applies without using the odd branch, so it is universal for the mirror and +5. A finite quotient may be a nondeterministic overapproximation or store variable precision, but not a deterministic parity-resolving congruence quotient. A finite quotient proof must explain how it recovers the bits consumed by halving.
