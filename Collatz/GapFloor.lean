import Collatz.Core

/-!
# How strong may a power-gap hypothesis ever be?

Several results in this tree take an external estimate for `|2^t − 3^a|` as a
hypothesis. `Range.LogBound` is the shape in use:

    ∀ t a d, 1856 < t → 0 < d → 3^a + d = 2^t → 2^t ≤ t^15 * d,

that is, `d ≥ 2^t / t^15`. The exponent 15 is not arbitrary — it comes from an
explicit lower bound for a linear form in two logarithms — and it is natural to
ask how far it could be pushed if a better estimate were quoted. This file
fixes the floor: **no exponent at or below 1.06 is available, ever**, because
the convergents of `log 3 / log 2` give pairs where the gap is smaller than
that. Any proposed strengthening must survive the pairs recorded here.

* `GapBound p q T` is the hypothesis `(2^t)^q ≤ t^p * d^q` for all `t > T`
  with `3^a + d = 2^t`, `d > 0`; the exponent is `p/q`, and
  `Range.LogBound` is `GapBound 15 1 1856`.
* `gap_65`, `gap_485`, `gap_24727`, `gap_125743`, `gap_301994`: for these
  convergent pairs, `t * d < 2^t`. All are checked by the kernel.
* `not_gapBound_one`: `¬ GapBound 1 1 1856`.
* `not_gapBound_106`: `¬ GapBound 53 50 1856`, so exponent `1.06` is refuted.
* `mirror_gap_1054`, `mirror_gap_176251`: the same floor on the other side,
  `t * (3^a − 2^t) < 3^a`, for arguments that need `3^a` above `2^t`.

Nothing here proves a gap estimate; it only bounds what may be assumed. The
admissible window for the exponent in a hypothesis of this shape is therefore
`(1.066, 15]` at present, the upper end being what the literature supplies and
the lower end being what the convergents forbid. Dirichlet's theorem says the
refutation at exponent 1 is not an accident of the five pairs below: infinitely
many pairs satisfy `t * d < 2 * 2^t`. The sharper statement that infinitely
many of them have `2^t` above `3^a` uses the alternation of convergents and is
left to the accompanying note.
-/

namespace Collatz.GapFloor

/-- The hypothesis family. `p/q` is the exponent of `t`; `Range.LogBound` is
`GapBound 15 1 1856`. -/
def GapBound (p q T : Nat) : Prop :=
  ∀ t a d : Nat, T < t → 0 < d → 3^a + d = 2^t → (2^t)^q ≤ t^p * d^q

/-! ## Convergent pairs with `2^t` above `3^a` -/

theorem gap_8 : 8 * (2^8 - 3^5) < 2^8 := by decide +kernel

theorem gap_65 : 65 * (2^65 - 3^41) < 2^65 := by decide +kernel

theorem gap_485 : 485 * (2^485 - 3^306) < 2^485 := by decide +kernel

theorem gap_24727 : 24727 * (2^24727 - 3^15601) < 2^24727 := by decide +kernel

theorem gap_125743 : 125743 * (2^125743 - 3^79335) < 2^125743 := by decide +kernel

theorem gap_301994 : 301994 * (2^301994 - 3^190537) < 2^301994 := by decide +kernel

theorem lt_24727 : 3^15601 < 2^24727 := by decide +kernel

theorem lt_125743 : 3^79335 < 2^125743 := by decide +kernel

/-! ## Refutations -/

/-- Exponent 1 is impossible: the pair `(15601, 24727)` already fails it. -/
theorem not_gapBound_one : ¬ GapBound 1 1 1856 := by
  intro h
  have hlt := lt_24727
  obtain ⟨d, hd⟩ : ∃ d, 3^15601 + d = 2^24727 := ⟨2^24727 - 3^15601, by omega⟩
  have hpos : 0 < d := by omega
  have key := h 24727 15601 d (by decide) hpos hd
  simp only [Nat.pow_one] at key
  have small := gap_24727
  omega

/-- Exponent `53/50 = 1.06` is impossible: the pair `(79335, 125743)` fails it.
The gap there is `2^t / t^1.0659…`. -/
theorem not_gapBound_106 : ¬ GapBound 53 50 1856 := by
  intro h
  have hlt := lt_125743
  obtain ⟨d, hd⟩ : ∃ d, 3^79335 + d = 2^125743 := ⟨2^125743 - 3^79335, by omega⟩
  have hpos : 0 < d := by omega
  have key := h 125743 79335 d (by decide) hpos hd
  have hdval : d = 2^125743 - 3^79335 := by omega
  rw [hdval] at key
  have refute : ¬ ((2^125743)^50 ≤ 125743^53 * (2^125743 - 3^79335)^50) := by
    decide +kernel
  exact refute key

/-! ## The same floor on the other side -/

theorem mirror_gap_19 : 19 * (3^12 - 2^19) < 3^12 := by decide +kernel

theorem mirror_gap_1054 : 1054 * (3^665 - 2^1054) < 3^665 := by decide +kernel

theorem mirror_gap_176251 : 176251 * (3^111202 - 2^176251) < 3^111202 := by
  decide +kernel

end Collatz.GapFloor
