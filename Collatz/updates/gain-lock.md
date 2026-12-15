# A uniform inverse-gain gap on one orbit in each escaping component

For the ordinary shortcut map T let g(x,t) = 3^a / 2^t, with a the
odd count through t moves. Call paths from x and y competitors at
(t,s) if T^t x = T^s y. There is no ordering requirement on x and y.
A strictly better competitor has g(y,s) > g(x,t).

**Lean results.** In [Steer.lean](../../optional/sieve/Sieve/Steer.lean)
the new section is in the namespace Collatz.Gain.

* `finite_test` proves that NoDivergence is equivalent to every positive
  x admitting a strictly better competitor. Each witness is checked by
  finite integer arithmetic. There is no bound here on the search time.
* `component` proves that in **each** escaping component one can choose
  a positive x and a single real q strictly between 0 and 1 such that
  at every t, every competitor at every s has gain either exactly
  g(x,t) or at most q g(x,t). This is the predicate `Locked`.
* `criterion` proves that NoDivergence is equivalent to the absence of
  such an x. In particular it would suffice to find, for every x and
  every q < 1 close to one, a competitor of relative gain above q
  and different from one. The competing paths may depend on q.

**Cycles.** A repeat at i < j is already a strict witness with y=x,
s=i and t=j. The positive cycle between the visits has gain below
one. Thus the finite test does not distinguish nontrivial cycles
from convergence. The remaining cycle obligation is exactly
NoNontrivialCycle in [Core](../Core.lean).

## Why maximality holds simultaneously

The inverse maximum in [rStation 178](https://rstation.ai/problems/collatz/papers/178)
is a useful fixed-target quantity. Here the targets can run along a
whole individual escape. The underlying reciprocal summability is
known (see [the MathOverflow discussion](https://mathoverflow.net/questions/513539)
and [rStation 28](https://rstation.ai/problems/collatz/papers/28)).
The Lean argument derives the weaker bound it needs from Core alone
with Mathlib for sums and real analysis.

For an injective orbit put

    L(x) = sup_t T^t(x)/g(x,t).

The quotient is nondecreasing. Each odd input u contributes a
multiplicative factor 1+1/(3u), with even inputs contributing 1.
The theorem `reciprocal` bounds all partial sums of reciprocal states
by 600. This deliberately loose constant is uniform. Thus
x ≤ L(x) ≤ exp(600)x, and `linear` gives the exact transport law

    L(T^t x) = g(x,t) L(x).

For the reciprocal estimate, among visited states in [2^k,2^(k+1))
at most 2^k q₀^(2k) can have their k-step image at or below that
threshold, by injectivity. Every other state's Core weight is at
least (28q₀)^k/2, by `weight_bound`. Here q₀=199/200 and the orbit
stays above 7 since lower starts reach a repeat. The shell's entire
weight is 55^k. Since 55 ≤ 56 q₀² the visited population is at most
3·2^k q₀^k. Summing the geometric series gives 600.

Two orbits in one component meet, allowing clocks to differ. They
are all injective if one is. At a meeting the relative gain of the
other source is exactly L(x)/L(y), independent of the clocks.
Minimize L over the component, possible because sublevel sets are
finite. The next strictly larger height is separated from the
minimum, proving the uniform gap. Ties are allowed. Conversely an
orbit with this gap cannot repeat by the cycle comparison.

## Consequences on paper

1. **Stabilization.** Fix any escaping x, even away from the minimum.
   For each c>0, the sources y reaching T^t x with relative gain at
   least c form increasing sets as t grows, by extending both paths.
   Every such y is at most L(x)/c. Thus these sets become constant,
   including all ties. Each y has just one arrival time at that target
   by injectivity. Eventually the maximizing sources are exactly the
   component minimizers of L. The maximizing arrival time minus t and
   the corresponding odd count minus the original count are eventually
   constant, by unique factorization and extension. This gives no
   effective last change.
2. **Late first contacts.** Count each source y in the component once,
   at its first meeting along x, including contacts at t=0. For s>1
   the sum of relative gains to the power s is at most L(x)^s ζ(s).
   In particular the best relative gain at a genuinely new contact
   tends to zero (take zero on empty dates). A forced supply of new
   visitors with relative gains bounded below would rule out escape.
3. **Ternary test.** At a minimizing x every nonempty prefix has
   gain strictly above one, by comparison with the empty path and
   unique factorization. At its endpoint no legal inverse path may
   use fewer steps for the same odd count. More generally, an inverse
   word with d extra odds and e extra steps has 3^d / 2^e either one
   or at most q. Legality with b odd inverses is just a residue test
   mod 3^b, since the inverse moves are doubling and (2y−1)/3.
   At positive integer targets legality guarantees positive lifting.

## Controls and open step

For the mirror the odd correction has opposite sign. Its cycle
5 → 7 → 10 → 5 has gain 9/8. Repeating that lap gives unbounded
competing gains at the same target. In particular the positive cycle
inequality used here fails. For +5 the signs persist. On an injective
orbit only finitely many visits are below 40. On the remaining tail
the same one-step weight bound works (the odd multiplier is at most
(3+5/40)/2, bounded by (35/28)²). The height argument therefore
transfers, with adjusted correction, and the +5 cycle through 1 is
still admitted by the finite test.

The missing step is to force an improving or arbitrarily close
unequal competitor for every candidate. A density statement about
the distribution of the optimum at individual targets cannot exclude
one orbit of simultaneous maximizers.
