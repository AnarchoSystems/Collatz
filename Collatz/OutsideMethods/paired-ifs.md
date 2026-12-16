# A rational iterated-function system with an explicit sign test

Date: 2026-12-16. Status: informal paper argument; not kernel-checked.

Motivation: Brown, Chousionis, Leykekhman, Urbański, [Rigorous Hausdorff dimension estimates for continued fractions](https://arxiv.org/abs/2612.22903), submitted 14 December. Their transfer operator method is for a different IFS; here the paired affine subsystem can be analyzed exactly.

**Paper lemma.** Pair affine maps f_0(z)=(3z+b)/4 and f_1(z)=(3z+2b)/4 have common ratio 3/4 and fixed points b and 2b. Each sends I=[min(b,2b),max(b,2b)] into I, and their images overlap and cover I. The unique compact invariant attractor is I: contraction on nonempty compact sets in Hausdorff distance gives uniqueness, and the interval is a fixed set. Every periodic composition has its unique fixed point in I (iterate it from any point of I).

For b=1 every positive integer orbit realizing a periodic sequence of these pairs has its pair-boundary points in {1,2}, hence only the trivial shortcut cycle. For b=−1 none is positive; +5 permits nontrivial paired cycles, e.g. 5↦10↦5. The interval attractor itself has full dimension 1, so a real dimension deficit cannot provide a general obstruction even here. The restriction is very strong (every pair has one odd step), no general cycle or escape exclusion.
