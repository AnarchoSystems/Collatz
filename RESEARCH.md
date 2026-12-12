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

## 1. Invariant colourings and signed boundaries — active

Colour one component avoiding 1 by 1, the rest by 0. Write g(n) =
f(n+1) − f(n). Compare signed sums over binary and ternary blocks,
retaining their orientation. Test the basins of 5 and 17 separately
and together on the minus side. Look for directional inequalities
that survive summation with bounded endpoint terms. Earlier work in
Collatz/Boundaries.lean uses unsigned changes.

## 2. Accumulated inverse corrections — queued

For odd predecessors 3x = 2^a y ∓ 1, sum the signed correction over
branches of an inverse tree. Try cancelling the multiplicative part
while controlling the remaining boundary terms. Test candidate
inequalities on the tree of 1, including its nonperiodic branches.

## 3. Recurrence without a periodic orbit — queued

A word of length k with a odd steps has 2^k T^k(x) = 3^a x ± C
with C positive if a > 0. A return detects the sign through 2^k − 3^a.
Try to retain this information for collections of near returns. Check
the error against C before using a recurrence principle. A cycle-only
argument leaves escape open.
