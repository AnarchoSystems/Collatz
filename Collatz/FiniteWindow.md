# Exclude factor-three exponential fits within 80 times the bit length

The goal is to force a failed WindowSize.Fit test from every shortcut start n > 2. WindowSize.sizes already proves the small-start exclusions and gives either the flat floor (k+2)² through 4k+10 or k ≥ 17 with the rising budget (2(15k+14)+1)(3k+2) ≤ n. I will combine these bounds with Envelope.imbalance and LocalEnvelope.ordered and document the limits for cycles, escape, and translated maps.
