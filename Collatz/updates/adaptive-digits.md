# Adaptive coding of numeral bits and parities (PR #171, result 1)

**Formal-pending.** Module [AdaptiveDigits.lean](../AdaptiveDigits.lean),
namespace `Collatz.AdaptiveDigits`, added unchanged. The PR reports a
local build that uses only the standard axioms. That build was **not**
reproduced here. The module depends on `run`, `odds` and `affine` from
Core.

## Statement

A `Model B` has three parts:

* a rule `useParity k r`, which says whether, after the prefix r = x mod
  2^k, the next symbol is the numeral bit ⌊x/2^k⌋ mod 2 or the parity of
  run x k;
* weights `weight k r s ∈ ℕ`;
* the condition `weight k r false + weight k r true = B`.

The score is the product of the weights of the chosen symbols along the
prefixes:

    score 0 x = 1,   score (k+1) x = score k (x mod 2^k) · weight k (x mod 2^k) (symbol k x).

The module proves three theorems:

* `flip`: symbol k (2^k + x) = ¬ symbol k x.
* `siblings`: for r < 2^k,
  score (k+1) r + score (k+1) (2^k + r) = score k r · B.
* `mass`: Σ_{x < 2^k} score k x = B^k.

## Argument

Adding 2^k leaves the prefix x mod 2^k unchanged, so the rule makes the
same choice. It flips the numeral bit at position k. It also changes
run x k by 3^(odds x k), which is odd (the affine identity), so it flips
the parity. Whichever symbol the prefix chooses, the two siblings
therefore receive opposite symbols, and their weights add to B. Summing
over prefixes and inducting on k gives `mass`. Dividing by B^k, the score
is a probability on residues mod 2^k for every adaptive mixture of
numeral and parity coding. This is the finite counting identity behind
entropy comparisons between binary numerals and parity words. Compare
[mixed-numerals](mixed-numerals.md) and
[logarithmic-digits](logarithmic-digits.md).

## Scope and controls

* **Cycles and escape.** This is a finite identity. It has no cycle or
  escape content.
* **Mirror and +5.** The flip uses only the fact that the k-step
  multiplier is an odd power of 3. The analogous identity holds for any
  odd translation, so nothing is separated. The Lean statement concerns
  the Core map only.
* **Open obligations.** Build and axiom check. The asymptotic entropy
  statements of the PR (the joint inequality and word counts) belong to
  other scheduled results and are not recorded here.

## Zero drift of polynomial-height samples (PR #171, result 2)

**Paper proof, checked here.** No Lean.

**Statement.** Let x_1, …, x_N be successive distinct positive inputs of
the shortcut map T, for example a least lap or an escape prefix. Suppose
that, along a subsequence N → ∞, their empirical parity processes
converge on cylinders to an ergodic law ν. Suppose also that at least
δN of the inputs are odd and ≤ N^D, for fixed δ, D > 0. Then

    ν[odd] = α = log₃2.

**Argument.** Let i < j be the first and last selected dates. Then
n = j − i ≥ δN − 1.

1. *The interval law is ν.* At each fixed offset, the empirical law of
   the parity process on [i, j) is at most (N/n) ≤ 2/δ times the segment
   law, up to O(1/N) boundary terms. Any subsequential limit is therefore
   T-shift invariant and absolutely continuous with respect to ν. Since ν
   is ergodic (extremal), such a limit equals ν. In particular the odd
   frequency on [i, j) tends to ν[odd].
2. *Height balance.* With a odd steps on [i, j),

       log₂ x_j − log₂ x_i = a log₂3 − n + Σ_odd log₂(1 + 1/(3x_t)).

   Both endpoints lie in [1, N^D], so the left side is O(D log N). The
   x_t are distinct positive integers, so the correction sum is at most
   Σ_{y ≤ N} 1/(3y ln 2) = O(log N).
3. Hence a/n = 1/log₂3 + O(log N / (δN)) → α, so ν[odd] = α.

**Remarks.** Small values at positive frequency therefore force the
limiting parity law to have zero drift, the hypothesis assumed in
[entropy-gap](entropy-gap.md) and in the ergodic part of
[mixed-numerals](mixed-numerals.md). It complements the one-sided bound
E g ≤ λ for stationary limits in [ternary-entropy](ternary-entropy.md).
Using it to bound h ≤ H₂(α) is part of the other scheduled results.

* **Cycles and escape.** Nothing forces a positive fraction of
  polynomially small values. On a cycle lap with a large minimum the
  hypothesis fails for D below the log height of the minimum. Nothing is
  excluded.
* **Mirror and +5.** The corrections log(1 ∓ 1/(3x)) and log(1 + 5/(3x))
  are still O(1/x), so the same argument gives zero drift. The maps are
  not separated.
* **Open.** Whether a counterexample orbit must satisfy the hypothesis
  for some D, or must have an ergodic parity limit.
