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
  statements of the PR belong to other scheduled results and are not
  recorded here.
