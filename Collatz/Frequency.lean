import Collatz.Ratio
import Collatz.Excursion

namespace Collatz.Range
open Windows

variable {x t a m : Nat}

theorem rational_gap {P Q B : Nat} (p : 0<P) (b : 0<B)
    (lo : (B+1)*3^Q<B*2^P) (hi : Close (2*1*t) (3^Q) (2^P))
    (pt : 0<t) (l : 3^a<2^t) : ¬Close (2*B*P) (3^a) (2^t) := by
  intro small
  have g := NearReturn.repeat_close (by decide : 0<1) pt hi
  unfold Close at g
  rw [Nat.one_mul,← Nat.pow_mul,← Nat.pow_mul] at g
  have u : a*P ≤ Q*t := by
    apply Nat.le_of_not_gt
    intro bad
    have d := Nat.pow_le_pow_right (by decide : 0<3) bad
    rw [Nat.pow_succ] at d
    have h := Nat.pow_lt_pow_left l (Nat.ne_of_gt p)
    rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm t P] at h
    omega
  have y := NearReturn.repeat_close b p small
  unfold Close at y
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm t P] at y
  have v := Nat.le_trans y (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) u))
  rw [Nat.pow_mul,Nat.pow_mul 3] at v
  obtain ⟨s,e⟩ := Nat.exists_eq_add_of_le (show 1≤t from pt)
  have f : 3^Q < 2^P := by
    rw [Nat.add_mul,Nat.one_mul] at lo
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_right ..) lo)
  rw [e,Nat.pow_add,Nat.pow_add (3^Q),Nat.pow_one,Nat.pow_one,
    ← Nat.mul_assoc,← Nat.mul_assoc] at v
  exact Nat.not_lt_of_ge v (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right lo (Nat.pow_pos (Nat.pow_pos (by decide))))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt f) _)))

set_option exponentiation.threshold 302000 in
private theorem benchmark :
    (16000000+1)*3^190537 < 16000000*2^301994 ∧
    4000000*2^301994 ≤ 4000001*3^190537 := by decide +kernel

theorem finite_min (large : 65536≤m) (floor : ∀ i, m≤run x i)
    (pt : 0<t) (ret : run x t=x) (small : t≤2000000) : m≤2^65 := by
  have px := Nat.lt_of_lt_of_le (by omega : 0<m) (show m≤x from floor 0)
  have v := cycle_ratio _ _ px pt ret
  have h : Close (2*1*t) (3^190537) (2^301994) := by
    have tmp {A C : Nat} (l : C≤A) (k : 4000000*A≤4000001*C) :
        Close (2*1*t) C A := by
      unfold Close
      have g := Nat.mul_le_mul_right (A-C) (show 2*1*t≤4000000 by omega)
      rw [Nat.mul_sub,Nat.mul_sub] at g
      rw [Nat.add_mul,Nat.one_mul]
      have := Nat.mul_le_mul_left (2*1*t) l
      omega
    exact tmp (Nat.le_of_lt (by decide +kernel)) benchmark.2
  have bad := rational_gap (by decide) (by decide) benchmark.1 h pt v
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt v)
  have z := Factors.deficit px ret floor e.symm
  have w : 2^t < (2*16000000*301994+1)*d := by
    unfold Close at bad
    omega
  have u := Nat.mul_lt_mul_of_pos_left w pt
  rw [← Nat.mul_assoc] at u
  have y := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt z u)
  omega


theorem tall_min (large : 65536≤m) (floor : ∀ i, m≤run x i)
    (ret : run x t=x) (big : 2000000<t) (ext : LogBound) : m≤t^16 := by
  have px := Nat.lt_of_lt_of_le (by omega : 0<m) (show m≤x from floor 0)
  have v := cycle_ratio _ _ px (by omega) ret
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt v)
  have z := Factors.deficit px ret floor e.symm
  have pd : 0<d := by omega
  have u := Nat.le_trans z (Nat.mul_le_mul_left t (ext t _ d (by omega) pd e.symm))
  rw [← Nat.mul_assoc t,← Nat.pow_succ'] at u
  have : 3*m ≤ t^16 := Nat.le_of_mul_le_mul_right u pd
  omega

private theorem choose_width (big : 2000000<t) (small : m≤t^16) :
    ∃ q, m≤2^(65*q) ∧ 464*2^(2*q+8*(q/11))≤t := by
  suffices ∀ q, m≤2^(65*q) → ∃ q, m≤2^(65*q) ∧ 464*2^(2*q+8*(q/11))≤t from
    this m (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  intro q h
  induction q with
  | zero => exact ⟨0,h,by omega⟩
  | succ q ih =>
    by_cases v : m≤2^(65*q)
    · exact ih v
    refine ⟨q+1,h,?_⟩
    by_cases u : q<6
    · have a := Nat.pow_le_pow_right (by decide : 0<2)
        (by omega : 2*(q+1)+8*((q+1)/11)≤12)
      omega
    have r : 2^(4*q)<t := by
      apply Nat.lt_of_not_ge
      intro b
      have l := Nat.le_trans small (Nat.pow_le_pow_left b 16)
      rw [← Nat.pow_mul] at l
      exact v (Nat.le_trans l (Nat.pow_le_pow_right (by decide) (by omega)))
    apply Nat.le_trans _ (Nat.le_of_lt r)
    apply Nat.le_trans (Nat.mul_le_mul_right _ (show 464≤2^9 by decide))
    rw [← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    by_cases z : q+1<11 <;> omega

theorem long_frequency (large : 65536≤m) (floor : ∀ i, m≤run x i)
    (ret : run x t=x) (fresh : Fresh x t) (big : 2000000<t) (ext : LogBound) :
    t≤1432*total (states x t) (high m) := by
  obtain ⟨q,l,room⟩ := choose_width big (tall_min large floor ret big ext)
  let r := q/11
  let H := total (states x t) (high m)
  have b := excursions large l r floor ret fresh
  have u := Nat.mul_le_mul_left (r+1) (show 2*(232*2^(2*q+8*r))≤t by unfold r; omega)
  have w := Nat.mul_le_mul_right H (show r+1+65*q≤716*(r+1) by unfold r; omega)
  rw [Nat.mul_left_comm] at u
  rw [Nat.mul_assoc] at w
  apply Nat.le_of_mul_le_mul_left _ (show 0<r+1 by omega)
  rw [Nat.mul_left_comm (r+1) 1432]
  unfold H at w
  omega

variable {M : Nat}

theorem finite_frequency (c : Lap x m M) (large : 65536≤m)
    (pt : 0<t) (ret : run x t=x) (fresh : Fresh x t) (small : t≤2000000) :
    t≤1432*total (states x t) (high m) := by
  have floor (i : Nat) : m≤run x i := (c.bounds (x:=run x i) ⟨i,rfl⟩).1
  have l := finite_min large floor pt ret small
  have g : 3005*m<1000*M := by
    apply Nat.lt_of_not_ge
    intro b
    have v := Strip.period ⟨c,large,b⟩ fresh 1 l
    have := floor 0
    rw [run] at this
    have := no_short_cycles x t (by omega) pt (by omega) ret
    omega
  have e : M∈states x t := by
    obtain ⟨i,rfl⟩ := c.high
    apply List.mem_map.mpr
    refine ⟨i%t,List.mem_range.mpr (Nat.mod_lt i pt),?_⟩
    conv => rhs; rw [← Nat.div_add_mod i t,run_add,run_cycle _ _ _ ret]
  have z (xs : List Nat) (u : M∈xs) : 0<total xs (high m) := by
    induction xs with
    | nil => contradiction
    | cons y ys ih =>
      unfold total at *
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp u with rfl|a
      · rw [high,ite_eq_left g]; omega
      have := ih a
      omega
  have := z _ e
  have v := excursions (q:=1) large l 0 floor ret fresh
  omega

theorem frequency (c : Lap x m M) (big : 2<x) (pt : 0<t)
    (ret : run x t=x) (fresh : Fresh x t) (ext : LogBound) :
    t≤1432*total (states x t) (high m) := by
  have large : 65536≤m := by
    apply Nat.le_of_not_gt
    intro low
    obtain ⟨i,v⟩ := c.low
    have h := descentOK_sound _ _ small_65536 m c.pos low
    rw [← v] at h
    obtain ⟨j,w⟩ := hits _ (rewind _ i h)
    exact Nat.not_le_of_lt big (cycle_trivial x t j pt ret w)
  by_cases s : t≤2000000
  · exact finite_frequency c large pt ret fresh s
  exact long_frequency large (fun i => (c.bounds (x:=run x i) ⟨i,rfl⟩).1) ret fresh (by omega) ext

end Collatz.Range
