# How few odd classes suffice for universal entry?

[The paper proof](../polymaps/SparseCapture.md) closes the outside-start
gap in the [density embedding](../polymaps/FIXED_SPACE.md). It retains
every even step and changes a vanishing fraction of odd inputs. Hitting
1, boundedness and divergence remain PSPACE-complete on all positive
binary starts for each fixed quadratic construction.

The entry test selects an odd start when its first run of odd states
is longest in an h-step shortcut window, ties included. A missed window
exposes a longer run. The ordinary shortcut has exact worst odd entry
delay q(h−1)−q(q+1)/2 for h ≥ 5, where q = floor((h−2)/2).
The entry density Θ(1/h) has optimal order among h-bit tests with
uniformly bounded delay from odd starts.

The result concerns density and permits a refined residue table inside
the simulation. It gives no hardness result for pure return, the
unchanged shortcut or a single odd rule. The mirror and +5 controls
share the capture argument. The proof and finite checks are outside Lean.
