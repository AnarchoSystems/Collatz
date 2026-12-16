# Independent paired moves give a reverse 3-adic metric

Date: 2026-12-16. Status: informal paper argument; not kernel-checked.

**Paper lemma.** Restrict words to m chronological pairs, each independently 10 or 01. Write the choice e_j∈{0,1} for pair j, with 01 corresponding to 1. Then
C(e)=b∑_{j=0}^{m−1}(1+e_j)4^j3^{m−1−j}.
If b is coprime to 3 and e,f differ, let J be their last differing pair. The contribution at J has valuation m−1−J and earlier differences have strictly larger valuation, so v_3(C(e)−C(f))=m−1−J.

In particular C is injective mod 3^m, giving 2^m terminal correction residues. Unlike the 2-adic first-difference metric, this metric measures agreement from the end. Mirror and +5 pass unchanged. The restriction forces one odd letter per pair, so it samples contracting words, not arbitrary survivor paths. A possible extension is to replace pairs by equal-weight blocks whose correction differences have controlled 3-adic valuation.
