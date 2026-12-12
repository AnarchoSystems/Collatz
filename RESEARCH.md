# A contradiction from the mirror

The shortcut maps are T±(2n) = n and T±(2n+1) = 3n+2 or 3n+1.
Negation exchanges their actions on opposite halves of the integers.
We want a consequence of a component avoiding 1 that is impossible
on the positive side. A component means all positive starts sharing
an eventual orbit, allowing different times.

## Tests before accepting a new reduction

* Exhibit the object on the minus side. Prove that the proposed open
  bound fails there and identify the step sensitive to the sign.
* Explain what excludes the component of 1.
* Cover both cycling and escaping trajectories, or label a partial result.
* Reject a disguised restatement of reachability. Record a failed method
  with its obstruction so we can cross it off without losing the evidence.

## 1. Invariant colourings and signed boundaries

Colour one component avoiding 1 by 1, the rest by 0. Write g(n) =
f(n+1) − f(n). Compare signed sums over binary and ternary blocks,
retaining their orientation. Test the basins of 5 and 17 separately
and together on the minus side. Look for directional inequalities
that survive summation with bounded endpoint terms. Earlier work in
Collatz/Boundaries.lean uses unsigned changes.

## 2. Accumulated inverse corrections

For odd predecessors 3x = 2^a y ∓ 1, sum the signed correction over
branches of an inverse tree. Try cancelling the multiplicative part
while controlling the remaining boundary terms. Test candidate
inequalities on the tree of 1, including its nonperiodic branches.

## 3. Recurrence without a periodic orbit

A word of length k with a odd steps has 2^k T^k(x) = 3^a x ± C
with C positive if a > 0. A return detects the sign through 2^k − 3^a.
Try to retain this information for collections of near returns. Check
the error against C before using a recurrence principle. A cycle-only
argument leaves escape open.

### Result 1a. ~~Eliminate reflected boundaries with a fixed enlargement~~

For offset b = 1 (minus) or 2 (plus), the exact signed identities are

    g(n) = g(2n) + g(2n+1)
    g(3n+b) + g(3n+b+1) + g(3n+b+2) = g(2n+1) + g(2n+2).

Both telescope. Run `python3 scripts/colourings.py` to see three mirror
examples. Their first 65,536 differences have respectively 17,300,
18,483 and 17,559 changes, with signed sums 0, 1 and 1.

**Lean theorem** `Collatz.Reflection.reflect`. Given any window width B
and positive integer K, all sufficiently large multiples M of a suitable
D admit the following construction for every invariant mirror colouring f.
There is a binary colouring h with h(1) = 0, h(x) = h(T₊ x) for every
x ≤ KM, and h(M−y) = f(y) simultaneously for 1 ≤ y ≤ B. In particular
one can force h(M−5) = 1 and h(M−4) = 0. No fixed linear enlargement
of the range of equations can exclude even this particular boundary.

Start a plus orbit x and a minus orbit y with x+y = M. Their sum z
changes by factors 1/2 or 3/2 while even. After a odd steps,

    a z + 6KM y ≤ 6KB z

holds until and including the first exit of x above KM. Each odd step
uses the minus correction to gain one unit of a. This bounds a and y,
and hence the total time, since even steps strictly decrease y. Taking
M sufficiently divisible keeps z divisible by 6KB+1 until exit. Thus
the exit vertex alone recovers y by its negative residue. Colour each
start by its exit label, using zero if it never exits. This argument
requires no periodicity on either side.

The colouring can violate equations above KM. Nothing here constructs
a Collatz counterexample or forces the boundary to be the first one.
Global sums and arguments exploiting minimality remain open.

### Result 2a. ~~Make the normalized endpoint vanish by equal splitting~~

Follow two distinct odd predecessors per vertex, with equal probability.
Write P for the product of factors 3/2^a along the path from the root,
initially 1. Across 2^a y = 3x+1 the normalized value Py loses P/2^a.
The mirror gains that amount. This sign change is real, but the
accumulated plus loss is too small for this argument.

**Lean theorem** `Collatz.Correction.survives`. At every depth at least
5/12 of the initial value survives on average. For a finite tree clear
all powers of two with one common denominator. The Lean statement uses
layer totals, distinct odd labels, and a cap by the scaled root M.
`edge` checks the single-edge accounting. To apply it to a full binary
tree, each parent occurs twice as input, outgoing values never increase,
and labels at equal depth are distinct since each odd input determines
its next odd value uniquely. No assumption of distinctness across
different depths is needed.

Indeed, at depth n the loss for input 2i+1 is at most M/(6i+4).
Of 2^n distinct indices, at most 2^(n−1) are below 2^(n−1). Peeling
the larger half recursively bounds the sum by (3+2n)M/12. The mean
loss summed over n ≥ 1 is at most 7M/12. This covers the component
of 1 as well. Concentrating weight on rare branches is a separate
question. For escaping paths see also `Growth.lean` and its uniform
correction bound.

### Result 3a. ~~Use relative closeness and a fixed modulus to detect the sign~~

**Lean theorem** `Collatz.NearReturn.any_pattern`. Fix any B ≥ 2, modulus
q ≥ 1, factor F, lower cutoff N, and target m coprime to 3. Specify any
finite sequence of up and down directions. A single orbit leading to m
contains segments x → y of the specified directions in that order, with

* x,y > N and x ≡ y modulo q,
* max(x,y) ≤ (1+1/B) min(x,y),
* 2^t y = 3^a x + c with c > 0 and |x−y| > F c.

Upward segments have 3^a > 2^t, the slope sign of a mirror cycle.
Downward segments necessarily have 3^a < 2^t. Putting m = 1 gives
all these patterns on convergent trajectories. A hypothetical bad
component would also admit them by taking a target after an odd step.
The construction allows arbitrary connecting stretches. It gives
neither infinite recurrence on one orbit nor a bound on total time.

To construct a segment, approximate 1 by 3^j/2^e from the chosen side.
Prescribe j odd steps per e-step block for q+1 blocks. Two block
endpoints agree modulo q. The initial precision ensures that even
the product over all intervening blocks is close to 1. Translating
the segment start by 2^t q times an integer preserves its parity word,
its congruence and its offset c. The miss grows without bound. Steer
the translated endpoint to the target using the progression theorem.
Taking modulus 3q keeps the new start coprime to 3, so we can prepend
another segment and build the pattern backwards.

The exact return identity reads (2^t−3^a)x = c − 2^t(y−x). Relative
closeness, congruence and repeated approximate returns together still
allow the last term to dominate. Any attempt to recover the cycle
argument this way needs additional control of the signed errors.
