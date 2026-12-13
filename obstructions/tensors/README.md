# Arithmetic tensor geometry and Collatz, 2026-12-13

Research handoff. These are paper calculations, with no imported
tensor theorem. The [active moving-form route](../../Collatz/MOVING.md)
uses a different paper from the release. Resume that one first.

## Source and verification map

Read the [release history](https://github.com/openai/math/blob/main/history.md#december-12-2026).
The GitHub tree lookup returned revision
0a7d702ba75db81ba09de7600adeefcd637588c1 for main. The following
links use main. Locally the searchable PDF extractions are in
/tmp/{euc26,atg26,adel26,oaimath3,oaimath0}.txt if still present.
The PDFs are the authoritative sources. No upstream build or
Comparator run was performed here.

* [Family 379 scope](https://github.com/openai/math/blob/main/lean/docs/379.md).
  [Euclidean geometry](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf),
  §§1, 4–5. Restrictions cannot raise a spectral price, products add,
  and sums cost at most the maximum plus a logarithmic overhead.
  A shared index costs log₂ of its dimension times normalized mean
  width, half-perimeter in a plane. Inspect the hypotheses of
  [EuclideanPrice](https://github.com/openai/math/blob/main/lean/OAI/LinearAlgebra/SpectralBooks/EuclideanPrice.lean)
  and [flatDiagonalLaw](https://github.com/openai/math/blob/main/lean/OAI/LinearAlgebra/SpectralBooks/FlatLaw.lean).
  The scope note limits the formal geometry to finite dimension.
* [Family 382 scope](https://github.com/openai/math/blob/main/lean/docs/382.md)
  explicitly excludes the general tensor bounds, Hodge comparison,
  monodromy and Mumford–Tate from the Comparator statements.
  [Comparator instructions](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/README.md).
  The [p-adic challenge](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PadicSchanuel.lean)
  is a specification with placeholders. Its
  [JSON](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/PadicSchanuel.json)
  names two results and three permitted standard axioms. The
  [solution](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/Theorem.lean)
  discharges hypotheses via many imported modules. See the specialized
  [height budget](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/PlaceComparison/TensorHeightBudget.lean)
  and [measurement inequality](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/PadicSchanuel/FinalBounds/MeasurementInequality.lean).
  A typeclass hypothesis in a helper need not remain in the final result.
* [Family 383 scope](https://github.com/openai/math/blob/main/lean/docs/383.md)
  and [ABC solution](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/ABC/Main.lean).
  The moving binary form statement below is used as a manuscript
  hypothesis. I have not identified a Comparator challenge stating
  that uniform moving-coefficient result verbatim.

## What supplies the strength

[Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)
Theorem 1.1 uses Y = Z + G + L, with Y a product of shared indices,
Z dyadic with b denominator bits, G integral divisible by 2^q entrywise,
and L small in relative Frobenius norm. Corollary 1.2 needs powers of
one fixed target, b/q tending to zero and relative error tending to
zero. A sum of subexponentially many restrictions of wire products
must then have a summand paying the target price to first order.
The matrix version (Theorem 2.1) uses a large minor surviving the norm
error. Divisibility forces a lower determinant bound and singular values
give an upper bound. The planar result can distinguish tensors with
identical flattening ranks, as in the three-site example after Cor. 1.2.
An application needs both an expensive label and a cheap competing
realization. An arbitrary table of orbit values supplies neither.

The stronger finite-place transfer (Definition 16.1 and Theorem 16.7)
has a growing parameter J, superpolynomial precision P with log P
polynomial, P≤H≤P poly(J), Q/P superpolynomial, log Q polynomial and
an inverse-polynomial or larger vanishing price gap g. It requires the
target format and fixed chart of §§16.1–16.2, complex error at most
2^(-P^(1/5)), a packet over a chosen finite place of at least inverse
polynomial weight and polynomial approximants F_v of degree ≤P at the
fixed local point with error ≤2^(-Q). Check also the size bounds and
condition (iii) on all sheets at every complex embedding over a set
of measure at least half. Certificates must bound price uniformly
over parameter assignments. The trace multiplier, interpolation and
tensor powers exploit this precision surplus. A prefix of length t
naturally gives Q=t and its raw coefficients already cost order t
bits. Taking powers multiplies both costs. Exact local equality with
a constant polynomial removes the precision problem only if one
can also meet the strict price-gap condition.

[Adelic comparison](https://github.com/openai/math/blob/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf)
Theorem A.1 is a genuine common structure. Work over a totally imaginary
number field (rational data extend to Q(i)), with planar sites, λ>0.
The global geometric functional H and distributions of local functionals
P_v are additive on tensor products. Local contractions at one site
cannot increase P_v. The gaps H(T)+λ log F_v(T)−P_v(T) are nonnegative,
and their weighted expected sum is bounded by λ times logarithmic
height. Use Frobenius at infinity and max norm at finite places.
The scalar case is the product formula. H.1 additionally needs its
specified variations, tests, packets and height hypothesis (H1).
No such Hodge system has been constructed from parity words.

[The p-adic Schanuel paper](https://github.com/openai/math/blob/main/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/paper.pdf)
§1 uses an algebraic locus on the exponential graph, independent
logarithmic directions, changes of radical markings, and a hypersurface
contact condition reducing the dimension of jets by one power. These
are crucial inputs to the transport argument. In Collatz the powers
of 3 at 2 lie in a single logarithmic direction after passing to
powers of 9. Powers of 2 are nonunits. The exponential theorem on the
open convergence disk gives no independence of the moving corrections.

## A concrete failure of the natural orbit tensor

Let A=3^a, D=2^t, C the additive correction, y=T^t x, and
M=[[A,C],[0,D]]. Put U(z)=[[1,z],[0,1]]. Then

    M U(x) = U(y) diag(A,D).

Every endpoint change of coordinates is unimodular over the integers.
One family U(x_i) works simultaneously on all overlapping segments
and the intermediate transformations cancel under composition. At
every finite place both directions are contractions. Thus Theorem A.1
would give exactly the same local measurements as for the diagonal.
At two unit-separated sites global H is log rank, also identical.
At infinity the product of singular values is AD and the sum of
their squares is A²+D²+C². The local direct-sum formula evaluates a
positive power sum of the singular values after unitary diagonalization.
Increasing |C| increases their spread at fixed product and increases
this sum. So the adelic product lower bound is weakest for the
corrected matrix, and already true on the diagonal. No contradiction.
This works for the signed mirror and fixed translations too. Raw
tensor powers preserve this obstruction.

A nontrivial probe must forbid independent endpoint basis changes.
Try a stack whose rows (A_i,C_i) at different times share one basis.
For i<j its minor is A_i 2^i C_{i→j}. At consecutive odd departures
the first one-step minor is exactly A_i 2^i. For a stack starting
at an odd input with all successive cuts, all minors are divisible
by A_i 2^i and that one minor attains it. Thus the raw common divisor
of minors loses most of the correction information again. A future
probe could force incompatible identifications via several independent
linear forms in the same starting integer. Show a genuine price gap
and control the height cost of copying labels before formalizing it.
In particular, arbitrarily many independent labels cannot be inferred
from one trajectory just by tensoring its digits.
