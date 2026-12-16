# Subexponential S-unit counting bounds shared multiplicative dictionaries

Date: 2026-12-16. Status: informal paper argument; not kernel-checked.

Source: Goel, [Breaking the Exponential Barrier for Unit Equations and Toric Mordell–Lang](https://hexagonmath.org/2612.01634v1), v1, 13 December 2026. The claimed two-variable bound is C_ε exp(ε r) for nondegenerate solutions in a rank-r multiplicative group over Q; conditional on the cited Vojta input, not independently checked here.

**Conditional deduction.** For odd-to-odd transitions 2^a y=3x+b, assume all x,y in a common multiplicative subgroup Γ of rank r of Q×. Enlarge by 2,3,b, costing at most three in rank. Then u=3x/(2^a y), v=b/(2^a y) satisfy u+v=1 and are nonzero. Distinct departure x yield distinct pairs, since u/v=3x/b. Therefore N such distinct transitions imply N≤C_ε exp(ε(r+3)). For an unbounded family of windows with N→∞ this gives r/log N→∞ (take ε arbitrarily small before the limit). For a fixed finite collection of multiplicative dictionaries, one may take their joint generated subgroup and apply the same bound to the rank of that larger group.

Ordinary, mirror (signed v), +5 all pass. Existing rank-sparsifier lower bounds can be stronger; this isolates a black-box transfer and can be used when only dictionary ranks are available. No upper bound on rank of counterexample windows is known, so no cycle or escape excluded.
