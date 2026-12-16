# One local move cannot preserve an integer terminal state

Date: 2026-12-16. Status: informal paper argument; not kernel-checked.

**Paper lemma building on the local swap formula.** Suppose b is coprime to 3. Two equal-length, equal-weight words differing by one adjacent interchange 01↔10 cannot both be realized from integer starts and finish at the same integer. If x,x' were those starts, subtract the terminal identities: 3^k(x−x')=±b2^j3^h. Since h≤k−1, the right side has 3-adic valuation h<k, contradiction.

This is stronger than just different corrections at a fixed start: even a shift of the start cannot fix the endpoint of a single swap. It applies also to b=−1 and +5; for multiples of 3 the exact necessary divisibility is v_3(b)≥k−h. Interpretation: the simplest dimer-style local move cannot be a path equivalence preserving both the integer endpoint and the clocks. Multiple swaps can have cancellations, so this is not a full collision obstruction. A nontrivial use would require forcing a collision between exactly one-edit neighboring histories.
