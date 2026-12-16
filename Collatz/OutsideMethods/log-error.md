# Quantify logarithmic tropical error on arbitrary finite windows

Date: 2026-12-16. Status: informal paper argument; not kernel-checked.

Motivation: Moosbrugger's [polynomial positivity construction](https://arxiv.org/abs/2612.22225).
**Paper lemma.** Let x_i be the positive shortcut states, x_i≥M>|b|/3 for 0≤i<t, and let k count odd departures. Then
`|log(x_t/x_0)−k log 3+t log 2| ≤ k |b|/(3M−|b|)`.
At even steps the error is zero. At an odd step apply |log(1+z)|≤|z|/(1−|z|) to z=b/(3x_i), then sum. Its sign is b's sign. Consequently on an escape x_i→∞ the per-step error tends to zero by Cesàro, but a bounded accumulation cannot be inferred. For a finite cycle the signed error is nonzero and exactly cancels the multiplicative drift.

The mirror has the opposite sign; +5 has the same sign but a different amplitude. No escape is ruled out because the odd-frequency discrepancy can absorb the error. This records the precise resource needed for an approximate max-plus treatment: control over the reciprocal-height sum, not just eventual largeness.
