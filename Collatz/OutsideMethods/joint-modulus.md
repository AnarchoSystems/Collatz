# Joint sparse ternary / mixed coprime steering

Date: 2026-12-16. Status: informal paper argument; not kernel-checked.

**Paper proposition.** Let q coprime to 6b, s≤m and b prime to 3. Condition on a possible residue C mod 3^s. This fixes precisely the last s independent paired choices. The first m−s remain independent and have unit weights mod q, so for every r modulo q the conditional probability of C≡r differs from 1/q by at most (q−1)/q cos(π/q)^{m−s}. Consequently each occupied ternary fiber is approximately uniform mod q, and the joint point error is at most 2^{−s}(q−1)/q cos(π/q)^{m−s}. The Chinese remainder theorem turns this into a statement mod 3^s q.

In particular if (q−1)cos(π/q)^{m−s}<1 every allowed fiber meets every q-residue. This is a finite combinatorial reachability result, not asymptotic orbit equidistribution. Mirror and +5 pass under the stated coprimality hypotheses. Compare the existing progression-steering bound; the value here is exact structure of the joint fibers for a restricted word class.
