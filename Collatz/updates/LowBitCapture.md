# Does uniform low-bit agreement limit orbit complexity?

[The paper construction](../polymaps/LowBitCapture.md) preserves any
prescribed k low output bits at every input and changes an arbitrarily
small fraction of odd inputs. All even steps and the cycle of 1 stay
unchanged. Using the [fixed quadratic source](../polymaps/FIXED_SPACE.md),
hitting 1, boundedness and divergence remain PSPACE-complete on all
positive binary starts.

A finite parity lift sends selected states toward a simulation while
keeping their required low bits. The proof gives the exact common
parity horizon, tracks the timing of entry into a cycle, and bounds
the necessary coefficient differences in the class quotient. These
are different maps for different precisions. Agreement at every depth
for one map would force equality.

The mirror and +5 admit the same construction with different cycle
lengths. The proof and finite checks are outside Lean. Neither implies
hardness for the unchanged classical map or for a single odd rule.
