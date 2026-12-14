# A finite power gap for the four-label strip

[Issue 33](https://github.com/AnarchoSystems/Collatz/issues/33) asks for
an integer proof of the finite estimate used in
[PR 32](https://github.com/AnarchoSystems/Collatz/pull/32).
The estimate compares a positive difference of powers with the period.
It has no input from a cycle and is independent of the logarithm bound.

## Results

[ScaledGap.lean](../optional/sieve/Sieve/ScaledGap.lean) uses Std
and [Powers.lean](Powers.lean). In namespace `Collatz.ScaledGap`,
`finite_gap` proves that for 0 ≤ q ≤ 304, 0 < t ≤ 22001 · 16^q,
a ≤ t, and 0 < d with 3^a + d = 2^t,

    t · 2^t ≤ 3 max(2^41, 2^(65(q−1))) d.

Here q−1 uses natural subtraction. This is the entire statement of
`FourLabels.FiniteGap` in PR 32, including q = 0. No external
computations or logarithmic estimates are assumed.

The theorem `long_period` gives a useful consequence even without
a bound for linear forms in logarithms. Suppose m > 2^41 and

* 3md ≤ t · 2^t,
* t ≤ 22001 · 16^q whenever m ≤ 2^(65q).

Then **t > 22001 · 16^304**. Indeed, any upper bound of that form
at q ≤ 304 gives m ≤ max(2^41, 2^(65(q−1))) by cancellation.
This rules out q = 0. At positive q it supplies the premise of
the next smaller period bound.

## How to verify large powers with small integers

Each row uses positive P and B and a nonnegative Q. T is the period
ceiling at the right endpoint, and the cost is tested at the left
endpoint. Lean checks the following three inequalities.

    2T · 2^P ≤ (2T+1) · 3^Q
    (B+1) · 3^Q ≤ B · 2^P
    P(B+T) ≤ 3 max(2^41, 2^(65(q−1)))

| q | Bits scanned | T |
|---|---:|---:|
| 0–1 | 19 | 22001 · 16 |
| 2–4 | 30 | 22001 · 16^4 |
| 5–12 | 63 | 22001 · 16^12 |
| 13–40 | 177 | 22001 · 16^40 |
| 41–304 | 1235 | 22001 · 16^304 |

The witnesses are the integer literals in the Lean file. The largest
P has 1235 bits, so expanding 2^P directly would be infeasible.
Instead `enclosure` starts with S = 2^2560 and scans zero-padded
P and Q from the most significant end. For the prefixes p and r
maintain integers L and U with

    L · 2^p ≤ S · 3^r ≤ U · 2^p.

Initially both equal S. Appending bits i and j squares the prefix
ratio and multiplies it by 3^j/2^i. Replace L by the floor of
L² · 3^j / (S · 2^i). Replace U by the corresponding floor using U
plus one. Squaring the old inequalities proves the new ones.
The implementation evaluates each rounded integer before recursing.
The five pairs of endpoint checks use ordinary Lean `decide`.

## From a comparison to a gap

The first comparison and t ≤ T imply 2^(Pt) ≤ 2 · 3^(Qt) by
`NearReturn.repeat_close`. If aP ≥ Qt+1 then
3 · 3^(Qt) ≤ 3^(aP) < 2^(Pt), a contradiction. Thus aP ≤ Qt.
By the second comparison and Bernoulli's inequality,

    (B+t) · 3^(aP) ≤ (B+t) · 3^(Qt) ≤ B · 2^(Pt).

Put X = 2^t and Y = 3^a. Then t X^P ≤ (B+t)(X^P − Y^P).
The elementary difference estimate X(X^P − Y^P) ≤ Pd X^P
yields tX ≤ P(B+t)d by cancellation (`power_gap`).
Retaining the factor t on the left is important at the smallest q.

## Application and controls

For an ordinary shortcut cycle above m, the positive correction
forces 3^a < 2^t. [Factors.deficit](FactorCycle.lean) gives the charge
3md ≤ t · 2^t. For cycles confined to [m,16m/5], the four-label
period bound supplies the other premise. Thus the least period
exceeds the stated ceiling unconditionally for m > 2^41.
The separate [Range.LogBound](Ratio.lean) hypothesis suffices to
exclude the remaining long cycles in this strip via PR 32.
Neither restriction implies a bound on wider cycles or escape.

The mirror has 3^a > 2^t on a positive cycle, so even the sign
premise fails. The small cycles through 1, mirror 5 and mirror 17
also fail the size premise. For a fixed positive odd translation b
the numerical theorem still applies, but the cycle charge becomes
3md ≤ bt · 2^t. In particular cancellation no longer gives the
same bound on m. The primitive narrow translated cycles in PR 32
are consistent with this distinction.

The Lean module is independent of PR 32. The following applications
were checked locally with both modules present and the standard axiom
audit. They are included here to make the exact hypotheses clear.

```lean
import Sieve.FourLabels
import Sieve.ScaledGap
open Collatz Collatz.Range
theorem combined32 {m x t : Nat} (large : 2^41 < m)
    (stay : ∀ i, m ≤ run x i ∧ 5*run x i ≤ 16*m)
    (pt : 0 < t) (ret : run x t = x) (ext : LogBound) : False :=
  FourLabels.cycle_bound large stay pt ret ext ScaledGap.finite_gap

#print axioms combined32
theorem long_strip {m x t : Nat} (large : 2^41 < m)
    (stay : ∀ i, m ≤ run x i ∧ 5*run x i ≤ 16*m)
    (pt : 0 < t) (ret : run x t = x) (fresh : Fresh x t) :
    22001*16^304 < t := by
  have pm : 65536 ≤ m := by omega
  have px : 0 < x := Nat.lt_of_lt_of_le (by omega : 0 < m) (show m ≤ x from (stay 0).1)
  have g := cycle_ratio x t px pt ret
  obtain ⟨d,w⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt g)
  have z := Factors.deficit px ret (fun i => (stay i).1) w.symm
  have pd : 0 < d := by omega
  exact ScaledGap.long_period large
    (fun q h => FourLabels.period pm h stay fresh) pt (odds_le x t) pd w.symm z
#print axioms long_strip
```
