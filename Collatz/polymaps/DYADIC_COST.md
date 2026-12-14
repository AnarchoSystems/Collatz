# Which simulations fit a single odd rule?

[DyadicCost.lean](../../optional/sieve/Sieve/DyadicCost.lean) checks a
time lower bound in Std. The classification and comparisons below
are paper deductions. In particular there is no universality or
decidability conclusion here for the ordinary Collatz map.

## Odd-prime registers under dyadic affine steps

Write a step x → y as

    2^h y + b = a x + c,     h,a,b,c ≥ 0.

This allows either sign of translation. A total affine branch on
an infinite arithmetic progression in the naturals must have
nonnegative slope. For a finite table take C the maximum of 2^h,
a+b and a+c over its branches. Equivalently a uniform bound suffices.
`Edge` and `Path` even allow arbitrary choices meeting the bound.

Suppose the input is x+s and the value after t steps is y+r, where
the nonnegative offsets s,r are at most M. If p is coprime to 2,
p^(k+1) divides x, p^k divides y and p^(k+1) does not divide y, then

    p^k ≤ (1+M) C^t.

This is `DyadicCost.tagged`. The unshifted version `direct` takes
M=0. In particular it applies when a register is the exponent of
an odd prime in the payload. Any fixed scale coprime to p may be
absorbed in x and y. No prime assumption beyond coprimality is
needed for the displayed divisibility statement.

**Proof.** By `compose`, the t-step equation is

    2^H (y+r) + B = A (x+s) + D

with 2^H,A,B,D each at most C^t. Appending a step replaces B by
aB+2^H b and D by aD+2^H c. These estimates explain the denominator
term in C. The difference between B+2^H r and D+A s is divisible
by p^k. It cannot vanish, since then p^(k+1) would divide 2^H y.
Both terms lie between zero and (1+M) C^t, proving the bound.

**Consequences on paper.** If C>1 and p>1 this costs at least
(k log p − log(1+M))/log C steps. With C=1, p^k cannot exceed
1+M. No step has C=0. Thus a direct decrement of arbitrarily large
registers is impossible at bounded cost even when the path depends
on the data and passes through arbitrary intermediate states. This
does not exclude variable-time algorithms, different encodings, or
nonlinear branches. With zero translations and no tags, the
difference vanishes identically, forbidding the decrement altogether.
Compare [OnePrime](OnePrime.lean) for the corresponding decidability
theorem for multiplicative maps.

The checked paths `ordinary`, `mirror`, `plus_five` use C=4,4,8
respectively. The examples in `controls` actually lose one factor
of 5, from exponent two to one.

| Rule on odds | Start | Steps | End |
| --- | ---: | ---: | ---: |
| (3x+1)/2 | 75 | 2 | 170 |
| (3x−1)/2 | 25 | 2 | 55 |
| (3x+5)/2 | 25 | 1 | 40 |

The same restriction holds on cycles and on escaping trajectories.
It distinguishes an encoding cost from the ability of a trajectory
to return or escape. It does not distinguish the signs of those
three translations.

## An elementary classification at modulus two

Fix positive integers a,b and use just the two rules

    F(2k) = k,     F(2k+1) = a k+b.

Write a=2^h A and b=2^h B, with at least one of A,B odd.
Each odd instruction is followed by h guaranteed halvings. Removing
these h steps gives the normalized odd rule Ak+B. Retain any further
halvings. This preserves the odd visits, with h additional steps per
odd input in the original map. Every positive start first reaches
its odd part.

| Normalized coefficients | Cycles | Escape |
| --- | --- | --- |
| A=1 | All starts eventually cycle in a fixed finite region | None |
| A=2, B=1 | Each odd y gives a cycle of least period h+1 | None |
| A=2, B>1 | None on positive inputs | Linear |
| Even A≥4 | At most the odd return 1 when B=1 | Exponential off that basin |
| Odd A≥3 | Mixed case left unclassified by this test | Depends on the rule |

For A=1 the normalized odd output is (y−1)/2+B. Above 4B it is at
most 3y/4 and the interval [1,4B] is forward invariant under the
normalized map. The original excursions from this interval stay
below or equal to 2^h 4B. Thus for fixed coefficients entry costs
O(bitlength) steps and the eventual periods are bounded.

For even A, B is odd. There are exactly h halvings before the next
odd value. In the coordinate k=(y−1)/2 the return is

    k ↦ (A/2) k + (B−1)/2.

This gives all three even rows, including the exception at k=0.
For linear growth with h>0 each intermediate phase is a fixed
multiple of the next odd term. Linear growth here concerns the
magnitude of values over time. In the fixed-return case only the
first stripping of initial twos can contribute to the transient.
Point reachability in the even rows is in polynomial time for binary
inputs. Test the initial stripping, then each of the h+1 phases
by arithmetic progression membership or by iterating a growing
geometric recurrence through the target bit length, treating a fixed
point separately. In particular every power-of-two a is covered.

For odd A≥3 the odd equation is (A y + 2B−A)/2. The ordinary,
mirror and +5 shortcut maps lie here with (A,B)=(3,2),(3,1),(3,4).
Here both parities occur among the odd outputs, and there is no
fixed bound on the immediately following halvings, since A is
invertible modulo each power of two. Unbounded possible stripping
by itself gives neither a simulation nor divergence.

## Comparing mechanisms

These are overlapping restrictions. Degree, modulus, denominator
primes and input encoding have different effects.

* A single quadratic odd rule can have infinitely many arithmetic
  cycles. For [triangular multiplication](POLYMAPS.md), each
  2^e−1 returns in e+1 steps with only one odd visit.
* [The timed interpreter](https://github.com/AnarchoSystems/Collatz/pull/55)
  uses several denominator primes to reset arbitrary computations.
  [The doubling table](https://github.com/AnarchoSystems/Collatz/pull/56)
  separates long periods, long transients and irregular escape.
  Neither construction implies efficient binary input encoding.
* [The quadratic reader](https://github.com/AnarchoSystems/Collatz/pull/52)
  accesses binary digits while tracking multiple register primes.
  [The fixed-space construction](https://github.com/AnarchoSystems/Collatz/pull/53)
  uses it to obtain hard reachability with period one on accepting
  inputs. It uses odd denominator primes and many odd branches.
  Its density modification preserves hardness even when the map
  agrees with the classical shortcut outside a set of arbitrarily
  small positive density. It does not preserve the two-rule syntax.

The single odd affine mixed case lacks these direct register
instructions. A simulation exploiting carries, variable-length coding
or another mechanism would need a separate analysis.
