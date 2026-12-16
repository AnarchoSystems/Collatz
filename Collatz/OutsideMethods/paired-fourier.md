# Fourier mixing of independent local swaps modulo odd q

Date: 2026-12-16. Status: informal paper argument; not kernel-checked.

Motivation: Hongliang Wang, [Discrepancy of sums of real powers and second-moment estimates](https://arxiv.org/abs/2612.20263). Its real-power estimates are not applied here; only the convolution/Fourier strategy is borrowed.

**Paper proposition.** For the above m independent pairs, let q≥5 be coprime to 6b. For any nonzero frequency h mod q the Fourier coefficient of C mod q is, up to unit modulus, ∏_j (1+exp(2π i h b4^j3^{m−1−j}/q))/2. Every coefficient inside h is a unit mod q, so no h-factor vanishes modulo q and the coefficient modulus is ≤cos(π/q)^m. Fourier inversion gives |Pr(C≡r)−1/q|≤(q−1)/q·cos(π/q)^m. Thus total variation ≤ (q−1)cos(π/q)^m/2.

This is exact for independently selected paired words, no random Collatz orbit assumption. It covers composite q prime to 6b. The hypothesis provides real freedom in the word; a fixed positive integer does not provide it. Mirror and +5 pass for q coprime to the respective translation. The target is to find independently movable equal-clock blocks in a family tied to one orbit.
