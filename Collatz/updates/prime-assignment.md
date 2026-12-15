# What does assigning each prime to one form cost?

15 December 2026. [PrimeAssignment.lean](../PrimeAssignment.lean)
gives an exact integer bound for one error term in the
[arithmetic reconstruction](../ArithmeticIncidence.md).

## Checked in Std

For a nonempty list of positive integers f_i, put P = ∏ f_i,
L = lcm_i f_i and R_i = ∏_{j≠i} gcd(f_i,f_j). Then

    P | L K    iff    every R_i divides K.

Indeed R_i times every f_j divides P. For j ≠ i, let f_i pay the
gcd with j and leave f_j intact. Conversely apply the
[pivot theorem](../DiagonalProduct.lean) with both lists equal to f.
The full row including its diagonal is f_i R_i. This proves aggregate.
In particular P/L is exactly the LCM of the R_i.

For the [cylinder sites](sharp-cylinder.md), require every distinct
pair to have different cuts with the earlier input odd. Replace
each gcd in the off-diagonal row product by the certificate D_ij.
The resulting LCM is the **least uniform K** as the common lift
varies (cylinder). To see necessity, make one pivot divisible by
its entire certificate product. This forces each incident certificate
into the corresponding gcd. Sufficiency follows from aggregate.

## Source argument and a refinement on paper

These are source readings in
[project-zeros/src/P](https://github.com/Deicyde/alpoge-dec14/tree/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-zeros/src/P).
The release was neither executed nor imported.

* M91655.v999155 and M69642.w494126 use pairwise nonproportional
  first rows of determinant-one integral matrices. Their values u_i
  on a primitive integer pair must be nonzero. M44465.w724149 bounds
  common divisors by the corresponding nonzero minor.
* M52947.w495577 chooses a maximum valuation index for each prime.
  M98749.w811495 uses its disjoint prime sets in M33237.w924390,
  proving the estimate M69642.w801447 with C ≥ 920 for the stated
  degree structure. In particular the proof of w169087 there charges
  k²·2 log(2H) times R·kR for passage from restricted to full sums.
* For f_i = |u_i| the retained weight is exactly log L, so the
  discarded weight is log(P/L). This is minimal over all assignments
  since none can retain more than the maximum at any prime.
  M38399.w029468 bounds each absolute local summand by its valuation
  times log p times the two centered norms. Thus that particular
  aggregate error is bounded by R·kR·log(P/L), using the same norm
  bounds. Other terms of the theorem still involve H and k.

For distinct odd input cuts i, the primitive rows (A_i,C_i) of
2^i T^i(x) = A_i x + C_i work on (x,1). After the first odd step
the last odd contribution makes C_i a unit modulo three, and A_i
is a power of three. Before it A_i=1. Each row extends by Bézout
to determinant one. Distinctness follows from the positive correction
between odd inputs. With f_i = T^i(x), passing to the actual linear
form values adds exactly (Σ i − max i) log 2 to log(P/L).
The cylinder theorem controls the remaining odd part.

## Where a lower bound can fail

M69642.w087282 is log p times b_p(y,φ_p(v_p(u) z)). For centered
y=z the result is exactly v_p(u) log p times ‖y‖². Indeed apply
M27767.w775584 to v_p(u)y and use homogeneity in the first
argument (M18843.w110835), with zero handled by M87397.w755473.
Summing gives ‖y‖² log |u| for nonzero u, independent of how the
prime factors are shared. For different centered arguments the lower
comparison in M18843.w429547 is with a polarized pairing that need
not be positive. Moreover the common first argument in w801447
is built from the whole family (M49581.v892529). The diagonal
calculation alone gives no admissible choice for that argument.

The [recurrent factors](turn-hits.md) may occur on even inputs plus
one, outside the odd list. Even a lower bound on log(P/L) for the
right list would not force a signed error or a local loss in M52081.
This limitation applies to cycles and escape. The integer identity
is independent of the map, including the mirror and +5. Can one
control the actual centered pairings on the primes lost in assignment?
