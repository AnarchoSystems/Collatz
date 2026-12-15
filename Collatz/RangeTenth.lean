import Collatz.RangeCode
import Collatz.PowerBracket

/-! A factor 3.12 range test. The finite threshold uses only Std. -/
namespace Collatz.Range.Nineteen
open PowerBracket

variable {n m M t : Nat}

theorem Strip.long (c : Strip n m M) (big : 2 < n) (pt : 0 < t)
    (ret : run n t = n) (fresh : Fresh n t) : 2^55 < t := by
  have pos : 0 < n := by omega
  have floor (i : Nat) : m ≤ run n i := (c.bounds (x := run n i) ⟨i,rfl⟩).1
  apply Nat.lt_of_not_ge
  intro small
  have h := ceiling pos floor pt ret (by decide) (by decide) small
    (certificate (by decide) (by decide) (by decide) large_test)
  have a := c.period fresh 9 (by omega)
  have b := finite_min c.large floor pt ret (by omega)
  have d := c.period fresh 4 (by omega)
  have e := ceiling pos floor pt ret (by decide) (by decide) (T := 4000) (by omega)
    (certificate (by decide) (by decide) (by decide) medium_test)
  have f := c.period fresh 2 (by omega)
  have g := finite_gap pt (by omega) (cycle_ratio _ _ pos pt ret)
  obtain ⟨r,er⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (cycle_ratio _ _ pos pt ret))
  have z := Factors.deficit pos ret floor er.symm
  have q : 2^t < 100000*r := by omega
  have w := Nat.mul_le_mul_right r (show 100000*t ≤ 96800000 by omega)
  have u := Nat.mul_lt_mul_of_pos_left q pt
  rw [← Nat.mul_assoc,Nat.mul_comm t 100000] at u
  have l : 3*m < 96800000 := Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt z u) w)
  have bound := c.period fresh 1 (by omega)
  exact Nat.not_le_of_lt big (no_short_cycles n t pos pt (by omega) ret)

theorem Strip.sparse (c : Strip n m M) (fresh : Fresh n t)
    (large : 2^55 < t) : t^16 < m := by
  suffices ∀ q, m ≤ 2^(19*q+6) → t^16 < m from
    this m (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  intro q h
  induction q with
  | zero => have := c.period fresh 0 h; omega
  | succ q ih =>
    by_cases small : m ≤ 2^(19*q+6)
    · exact ih small
    have b := c.period fresh (q+1) h
    have r : 47 ≤ q := by
      apply Nat.le_of_not_gt
      intro g
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : q+1 ≤ 47)
      omega
    have u : t ≤ 2^(8+(q+1)) := by
      rw [Nat.pow_add]
      exact Nat.le_trans b (Nat.mul_le_mul_right _ (by decide))
    apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left u 16)
    rw [← Nat.pow_mul]
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : (8+(q+1))*16 ≤ 19*q+6))
      (Nat.lt_of_not_ge small)

private theorem floor_bound (c : Lap n m M) (big : 2 < n) (pt : 0 < t)
    (ret : run n t = n) : 65536 ≤ m := by
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨i,v⟩ := c.low
  have h := descentOK_sound _ _ small_65536 m c.pos low
  rw [← v] at h
  obtain ⟨j,w⟩ := hits _ (rewind _ i h)
  exact Nat.not_le_of_lt big (cycle_trivial n t j pt ret w)

theorem finite_ratio (c : Lap n m M) (big : 2 < n) (pt : 0 < t)
    (ret : run n t = n) (small : t ≤ 2^55) : 78*m < 25*M := by
  apply Nat.lt_of_not_ge
  intro thin
  have h : Strip n m M := ⟨c, floor_bound c big pt ret, thin⟩
  obtain ⟨k,p,e,f⟩ := primitive n t pt ret
  have large := h.long big p e f
  exact f 0 t pt (by omega) ret.symm

theorem ratio (c : Lap n m M) (big : 2 < n) (pt : 0 < t)
    (ret : run n t = n) (ext : LogBound) : 78*m < 25*M := by
  apply Nat.lt_of_not_ge
  intro thin
  have h : Strip n m M := ⟨c, floor_bound c big pt ret, thin⟩
  obtain ⟨k,p,e,f⟩ := primitive n t pt ret
  have l := h.long big p e f
  have u := tall_min h.large (fun i => (c.bounds (x := run n i) ⟨i,rfl⟩).1)
    e (by omega) ext
  exact Nat.not_lt_of_ge u (h.sparse f l)

end Collatz.Range.Nineteen
