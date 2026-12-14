# How hard is convergence when only one point is periodic?

[The paper construction](../polymaps/ClockedDecision.md) adds a finite
clock to the [fixed quadratic reader](../polymaps/FIXED_SPACE.md).
Pure periodicity becomes the test x = 1. Hitting 1, boundedness and
divergence remain PSPACE-complete on all positive binary starts.

A decreasing integer rank forces every start, even in the middle of
a transfer, to reach 1 or a geometric escape regime in singly
exponential time. Two families attain exponential time and peak bit
length during loading while the simulated inputs stay fixed. The
convergent family has eventual period one and doubly exponential
peak value.

The map uses multiple odd prime tests and a quadratic read. This
separation gives no hardness result for the ordinary, mirror or +5
maps. The argument is a paper proof and has no Lean dependency.
