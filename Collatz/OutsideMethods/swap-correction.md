# Local two-branch swap as a correction generator

Date: 2026-12-16. Status: informal paper argument; not kernel-checked.

Motivation: Berggren, Borodin, George, [Tau functions in the dimer model](https://arxiv.org/abs/2612.18992), whose bilinear identities encode local graph moves. We do not assume Collatz forms a dimer model.

Let E(x)=x/2, O(x)=(3x+b)/2, b odd. The two chronological words 10 and 01 have affine maps (3x+b)/4 and (3x+2b)/4 respectively. Swapping them changes the numerator by b. In a word of length t with k odd letters, a swap at positions j,j+1 (zero based) changes the final numerator C in (3^k x+C)/2^t by ±b 2^j 3^h with h the number of odd letters strictly after the swapped pair. This follows by composing the common prefix and suffix. The swap keeps the length, weight and slope fixed.

This provides an independently movable arithmetic contribution, analogous to a local move but not a claim of equivalent paths. Every word has a distinct appropriate parity cylinder mod 2^t. For b=−1 the swap changes sign, +5 scales it by five. No cycle or escape excluded.
