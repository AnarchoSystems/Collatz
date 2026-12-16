# A 2-adic isometry for equal-weight correction words

Date: 2026-12-16. Status: informal paper argument; not kernel-checked.

**Paper lemma.** For word w of length t and weight k with odd positions i_1<…<i_k, define C(w)=b∑_{s=1}^k 3^{k−s}2^{i_s}. For two different words of equal weight and odd b, let j be their first differing bit index. Contributions at earlier shared odd positions cancel (their ordinal s is the same). At j exactly one word contributes an odd multiple of 2^j. All later contributions are divisible by 2^{j+1}. Thus v_2(C(w)−C(w'))=j.

Consequently the canonical start residues r(w)≡−3^{−k}C(w) mod 2^t obey the same first-difference valuation modulo 2^t. This is a fixed-weight version of the usual parity-cylinder bijection, not a new proof of that bijection. It also makes the correction coordinate itself a precise ultrametric encoding. It holds for mirror and +5. No integer orbit collision is forced. Compare the repository parity-sieve and tensor obstructions: any proposed compression of corrections must pay for this exact initial-bit information.
