import Collatz.Branch

namespace Collatz.Range
variable {n m M t : Nat}

set_option exponentiation.threshold 2000 in
set_option maxHeartbeats 6000000 in
private theorem small_gap : ∀ s : Fin 1857, 0<s.val →
    100000 * 3^((665*s.val-1)/1054) < 99999 * 2^s.val := by
  decide +kernel

set_option exponentiation.threshold 2000 in
theorem finite_gap {a : Nat} (p : 0<t) (l : t≤1856) (h : 3^a<2^t) :
    100000*3^a < 99999*2^t := by
  have v : 1054*a < 665*t := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp
    rw [Nat.mul_comm 1054,Nat.pow_mul,Nat.pow_mul]
    apply Nat.lt_of_lt_of_le (Nat.pow_lt_pow_left h (by decide : 1054≠0))
    rw [← Nat.pow_mul,Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide +kernel) _
  have g : a ≤ (665*t-1)/1054 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) g))
    (small_gap ⟨t,by omega⟩ p)


theorem Strip.long (c : Strip n m M) (big : 2<n) (pt : 0<t)
    (ret : run n t=n) (fresh : Fresh n t) : 1856<t := by
  have large : 2^65<m := by
    apply Nat.lt_of_not_ge
    intro low
    have := c.period fresh 1 low
    exact Nat.not_le_of_lt big (no_short_cycles n t (by omega) pt (by omega) ret)
  apply Nat.lt_of_not_ge
  intro l
  have g := finite_gap pt l (cycle_ratio _ _ (by omega) pt ret)
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (cycle_ratio n t (by omega) pt ret))
  have z := Factors.deficit (m:=m) (by omega) ret
    (fun i => (c.bounds (x:=run n i) ⟨i,rfl⟩).1) e.symm
  have q : 2^t < 100000*d := by omega
  have := Nat.mul_le_mul_right d (show 100000*t ≤ 3*m by omega)
  have f := Nat.mul_lt_mul_of_pos_left q pt
  rw [← Nat.mul_assoc,Nat.mul_comm t 100000] at f
  omega

private theorem scale (q : Nat) (l : 3≤q) : (232*2^(q+1))^16 ≤ 2^(65*q) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    rw [← Nat.add_assoc, Nat.pow_succ 2 (3+i+1), ← Nat.mul_assoc,
      Nat.mul_pow, Nat.mul_succ 65 (3+i), Nat.pow_add 2 _ 65]
    exact Nat.mul_le_mul ih (by decide)

theorem Strip.sparse (c : Strip n m M) (fresh : Fresh n t)
    (large : 1856<t) : t^16<m := by
  suffices ∀ q, m≤2^(65*q) → t^16<m from
    this m (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  intro q h
  induction q with
  | zero => have := c.period fresh 0 h; omega
  | succ q ih =>
    by_cases small : m≤2^(65*q)
    · exact ih small
    have b := c.period fresh (q+1) h
    have l : 3≤q := by
      apply Nat.le_of_not_gt
      intro g
      have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : q+1≤3)
      omega
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.pow_le_pow_left b 16) (scale q l))
      (Nat.lt_of_not_ge small)

/-- Integer consequence of the explicit two-logarithm bound, left external. -/
def LogBound := ∀ t a d : Nat, 1856<t → 0<d → 3^a+d=2^t → 2^t≤t^15*d

theorem Strip.impossible (c : Strip n m M) (big : 2<n) (pt : 0<t)
    (ret : run n t=n) (ext : LogBound) : False := by
  obtain ⟨k,p,e,f⟩ := primitive n t pt ret
  have l := c.long big p e f
  have s := c.sparse f l
  have g := cycle_ratio n k (by omega) p e
  obtain ⟨d,h⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt g)
  have z := Factors.deficit (m:=m) (by omega) e
    (fun i => (c.bounds (x:=run n i) ⟨i,rfl⟩).1) h.symm
  have pd : 0<d := by omega
  have u := Nat.le_trans z (Nat.mul_le_mul_left k (ext k _ d l pd h.symm))
  rw [← Nat.mul_assoc k,← Nat.pow_succ'] at u
  have : 3*m ≤ k^16 := Nat.le_of_mul_le_mul_right u pd
  omega

theorem ratio (c : Lap n m M) (big : 2<n) (pt : 0<t)
    (ret : run n t=n) (ext : LogBound) : 3005*m<1000*M := by
  apply Nat.lt_of_not_ge
  intro small
  have large : 65536≤m := by
    apply Nat.le_of_not_gt
    intro low
    obtain ⟨i,v⟩ := c.low
    have h := descentOK_sound _ _ small_65536 m c.pos low
    rw [← v] at h
    obtain ⟨j,w⟩ := hits _ (rewind _ i h)
    exact Nat.not_le_of_lt big (cycle_trivial n t j pt ret w)
  exact Strip.impossible ⟨c,large,small⟩ big pt ret ext

end Collatz.Range
