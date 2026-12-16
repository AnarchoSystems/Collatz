# Expand the local-move construction beyond contracting pairs

Date: 2026-12-16. Paper proof, finite tests; not kernel-checked.

## General equal-weight block swaps

Fix two length-L, weight-K binary words which differ by one adjacent interchange. If their corrections are C_0,C_1 (as in [the swap identity](swap-correction.md)), then Δ=C_1−C_0=±b2^j3^h with j the swapped position and 0≤h<K. Concatenate m independently chosen blocks. The resulting affine word has denominator 2^(Lm), slope numerator 3^(Km), and correction

    C(e) = Σ_{i=0}^{m−1} (C_0 + e_i Δ) 2^(Li) 3^(K(m−1−i)).

For b coprime to 6, the first unequal block I of e,f gives v₂(C(e)−C(f))=j+LI, and the last unequal block J gives v₃(C(e)−C(f))=h+K(m−1−J). To see this, factor the smallest power at the first (respectively last) unequal block; its remaining coefficient is a unit, all others divisible by the relevant prime. Hence the map of choices into residues mod 3^(Km) is injective. For any q coprime to 6b the independent variable coefficients are units, so the proofs of [Fourier mixing](paired-fourier.md) and [full support](finite-steering.md) apply verbatim, with ratio 2^L/3^K instead of 4/3. No primitive-root assertion required. Conditioning on C mod 3^(Ks) fixes the last s choices, leaving m−s independent choices, by the same valuation argument.

## Expanding test family

Take L=3, K=2 and chronological words 110 and 101. Their maps are (9x+5b)/8 and (9x+7b)/8. Correction difference is 2b; now the slope is 9/8>1, unlike the paired contraction. For b=1 or +5 every positive admissible start increases at every block boundary; for b=−1 it increases whenever the initial start is >7. It remains >7 because of that increase. These give arbitrary finite growing histories by the parity-cylinder bijection. The correction residues have distinct codes mod 9^m, and mod q the same Fourier bound holds; for example every q-residue is represented once m≥q−1, while holding an allowed suffix fixed if there are at least q−1 free earlier blocks.

For ordinary Collatz, the candidate infinite set is explicit: all x whose successive 3-bit windows are 110 or 101. Its 2-adic Haar measure is zero by cylinder counting (2^m/8^m), but if any fixed positive integer belonged to it, that orbit would escape, since the block-boundary states grow by at least 9/8. Equidistribution of the correction choices does not decide the intersection of this compact 2-adic set with positive integers. A sufficient way forward is a pointwise lower bound tending to infinity on the least positive representative among its level-m cylinders. Neither q-mixing nor the finite tests supplies such a bound. The mirror and +5 controls meet the hypotheses as well.

This is a restricted expanding subsystem and an exact arithmetic construction; no general escape or nontrivial cycle is excluded. It provides a tractable target for applying a future two-place separation estimate.

## Reproducible checks

Run `python3 scripts/outside_methods.py` from repository root. Executed locally on 2026-12-16:
- 3,066 paired word realizations, including exact endpoint and swap identities and finite metric comparisons,
- 180 mixing parameter cases with nested ternary fibers and numerical Fourier-bound checks,
- 1,530 expanding word realizations for b=−1,1,5, including exact parity and increasing block boundaries.

Finite enumeration is not a proof of an infinite claim. The Fourier tests use floating-point evaluation with a tolerance; the underlying bound has a paper derivation. No Lean toolchain was available in this session. No Lean modules or verification branches were modified.
