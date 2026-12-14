# Additive tags on finite-rank multiplicative registers

**Paper proof.** The conclusion concerns samples of integer orbits.
The external input is the unit-equation theorem below. There is no
Lean verification or priority claim.

## Statement

Fix a finite table of pairs (a,b), where a is a positive odd integer
and b is an integer of either sign. Consider positive odd states with

    2^e y = a x + b,     e ≥ 1.

Each jump may choose a different pair. Fix a positive integer H, a
nonempty finite set T of rational shifts and a finite-rank subgroup
G of the positive rationals under multiplication. Sample states of
the form x = s + u with s in T and u in G. Consecutive samples must
be separated by at least one and at most H odd jumps. Intermediate
states are unrestricted. Choose one representation per sample and
use it on both adjoining intervals.

There is an integer B depending only on the table, H, T and G with
the following properties.

* Every infinite sequence of such samples contains infinitely many
  sampled states at most B.
* If the sampled states are distinct and the first is x₀, their
  number is at most log₂(x₀) + O(1), with the same fixed data.
  The elapsed number of odd jumps is at most H times the number of
  gaps. Neither estimate bounds the total number of intervening
  halvings.

In particular the initial height term has coefficient one. This
argument supplies no algorithm for computing B.

## One interval

Let the samples x = s+u and y = t+v be separated by h jumps.
Index jumps from 0 to h−1. Let S_i be the sum of the exponents
strictly before jump i, E = S_h, A the product of the a_i and
A_i the product of the a_j strictly after i. Composing and dividing
by the full power of two gives

    v − A 2^(−E) u = A 2^(−E) s − t + Σ_i b_i A_i 2^(S_i−E).       (1)

All terms on the right are bounded in absolute value by one constant
K depending only on the table, T and H. Indeed each suffix product
is bounded, and S_i ≤ E. This step allows arbitrary division
exponents, even over one jump.

Move everything to the left and omit zero terms. All remaining
terms belong to the same group Γ obtained by adjoining −1, 2 and
the finitely many nonzero coefficients and shifts to G. Its rank
is finite. The sum has at most H+4 terms. Partition the indexed
terms into minimal nonempty vanishing subsums by repeatedly taking
one and removing it.

Consider the block containing v. Divide its other terms by −v.
They add to one and no nonempty subsum of them vanishes by
minimality. For a block of size l+1 the resulting ordered tuple
lies in Γ^l, a finite-rank subgroup of the multiplicative torus
over the complex numbers. By [Evertse, Schlickewei and Schmidt,
Theorem 1.1](https://arxiv.org/abs/math/0409604), there are only
finitely many such nondegenerate solutions for each l ≥ 2. For
l=1 the unique ratio is one. Since l ≤ H+3, all the nonzero
ratios have absolute value at least some fixed ε > 0.

If **any** right-hand term of (1) participates in this block, then
ε v ≤ K, even when the block also contains the other group term.
Thus y ≤ max |t| + K/ε. Take B to be a positive integer at least
this large. In the only remaining case the block consists exactly
of the two terms on the left. Hence

    y > B  implies  v = A 2^(−E) u.                                (2)

The finiteness theorem bounds the number of ratios. A bound on
their number alone does not give a lower bound for their sizes.

## Counting links

Choose an integer D ≥ 1 clearing the denominators of T and put
J = max_{s in T} |Ds|. At a sample x=s+u the quantity Du is a
positive integer. Define w = ν₂(Du). Then

    0 ≤ w ≤ log₂(Dx+J).

On every link with destination above B, (2) gives w_next = w−E
because A is odd. This costs at least one unit per link. An infinite
sequence cannot have a final tail of such links.

For distinct samples there are at most B links landing at or below B.
Before the first such link there are at most log₂(Dx₀+J) other links.
After each small landing there are at most log₂(DB+J) consecutive
large landings. Including the first sample gives the explicit form

    count ≤ 1 + log₂(Dx₀+J) + B (1 + log₂(DB+J)).

Since x₀ ≥ 1 this proves the stated bound. Distinctness is required
only of the sampled integers. The argument for infinite sequences
does not use distinctness.

## Sharpness and scope

[Yang, §7](https://doi.org/10.5281/zenodo.22554650) gives the ordinary
example x_j = 3^j 2^(L+1−j) − 1 for 0 ≤ j ≤ L. For j<L the next
odd jump has exponent one. All L+1 states are distinct and lie in
−1 + ⟨2,3⟩. The shifts cancel in (1), and w falls from L+1 to 1.
Here H=1 and the count is log₂(x₀+1). The coefficient of log₂ x₀
therefore cannot be reduced in general. Even the shortest fixed
word can admit infinitely many endpoint pairs across starts.

**Escape.** An escaping path cannot have this bounded-gap sampling
property. For a deterministic map an orbit with the property repeats
a small state and is eventually periodic. The same implication holds
if sampling begins only on a tail. This is not a density-zero theorem.

**Cycles.** Every cycle admitting infinite bounded-gap sampling for
the fixed data contains a state at most B. Distinct cycles of one
deterministic map are disjoint, so there are at most B such cycles.
The data must be fixed across cycles. A group generated separately
by the states of each cycle gives no uniform conclusion.

**Controls.** The ordinary, mirror and +5 maps use (3,1), (3,−1)
and (3,5). Their odd cycles through 1, 5 and 5 respectively give
sampleable cycles in the group generated by 5 and 7 with shift zero.
The mirror odd cycle is 5,7 and the +5 odd cycle is 5. The proof
does not distinguish these rules and gives no general descent result.

**Computational interpretation.** Fixed state tags added to products
of powers of fixed primes fit the hypothesis, including finitely many
rational scale factors absorbed in G. An infinite computation visiting
distinct such codes with bounded overhead in odd jumps is impossible
here. Several boundaries matter.

* A simulation with the i-th instruction taking i odd jumps has no
  fixed gap bound. Merely having many halvings inside one odd jump
  does not evade the result.
* [The quadratic reader](https://github.com/AnarchoSystems/Collatz/pull/52)
  is outside the affine table and allows an extra varying cofactor.
  Recording only its prime registers supplies no fixed group
  containing that cofactor.
* With infinitely many shifts one could always write x=(x−1)+1.
  Multiple denominator primes as in the
  [timed interpreter](https://github.com/AnarchoSystems/Collatz/pull/55)
  also lie outside this proof. The strict loss in (2) is essential.

## Sources and comparison

Yang's [preprint, §§7–8](https://doi.org/10.5281/zenodo.22554650)
exhibits the cancellation and treats unshifted multiplicative cosets
for positive odd affine rules. [rStation 137, §7](https://rstation.ai/problems/collatz/papers/137)
uses nondegenerate unit equations for uniform visits without a
division budget. These comparisons use the relevant manuscript
sections directly. Neither manuscript is assumed to be journal
peer-reviewed. The present argument allows vanishing subsums and
charges the exact two-term cancellation to the binary valuation.
It does not reproduce the stronger quantitative unshifted visit
estimates in [rStation 138](https://rstation.ai/problems/collatz/papers/138).
