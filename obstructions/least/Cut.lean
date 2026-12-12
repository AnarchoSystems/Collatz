import obstructions.least.Ladders

/-!
For any fixed time budget after the rise, a choice of odd cofactor
separates all the shorter rises from all the longer ones at a chosen cut.
-/
namespace Collatz.Cut

-- In coordinates x+1, an odd step is linear and an even step adds
-- one to the numerator. The total error is independent of the input.
theorem error (x t : Nat) :
    ∃ e < 3^t, 2^t*(run x t+1) = 3^(odds x t)*(x+1)+e := by
  induction t with
  | zero => exact ⟨0,by decide,by simp [run,odds]⟩
  | succ t ih =>
    obtain ⟨e,l,h⟩ := ih
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) t
    rw [run_add x t,odds_add x t,run,run,odds,odds,Nat.add_zero,
      Nat.pow_succ 2, Nat.mul_assoc,Nat.pow_succ 3,Nat.pow_add]
    by_cases q : run x t%2 = 0
    · refine ⟨e+2^t,by omega,?_⟩
      rw [q,Nat.pow_zero,Nat.mul_one,
        show 2*(step (run x t)+1) = (run x t+1)+1 by unfold step; split <;> omega,
        Nat.mul_add,Nat.mul_one,h,Nat.add_assoc]
    refine ⟨3*e,by omega,?_⟩
    rw [show run x t%2 = 1 by omega,Nat.pow_one,
      show 2*(step (run x t)+1) = 3*(run x t+1) by unfold step; split <;> omega,
      Nat.mul_left_comm,h,Nat.mul_right_comm (3^(odds x t))]
    omega

def top (m i : Nat) := 3^i*m-1
def slope (T m i s : Nat) := 2^(T-s)*3^(i+odds (top m i) s)

theorem scale {m T s : Nat} (i : Nat) (p : 0 < m) (large : 6^T ≤ m) (l : s ≤ T) :
    ∃ e < m, 2^T*(run (top m i) s+1) = slope T m i s*m + e := by
  obtain ⟨e,a,b⟩ := error (top m i) s
  have v : top m i + 1 = 3^i*m := Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) p)
  rw [v] at b
  refine ⟨2^(T-s)*e,?_,?_⟩
  · have u := Nat.mul_lt_mul_of_pos_left a (Nat.pow_pos (by decide : 0 < 2) (n:=T-s))
    have w := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le T s))
      (Nat.pow_le_pow_right (by decide : 0 < 3) l)
    rw [← Nat.mul_pow] at w
    exact Nat.lt_of_lt_of_le u (Nat.le_trans w large)
  unfold slope
  conv => lhs; rw [← Nat.sub_add_cancel l, Nat.pow_add]
  rw [Nat.mul_assoc,b,Nat.mul_add,Nat.pow_add]
  ac_rfl

theorem above (x v T t : Nat) (l : t ≤ T) (h : x+1 ≤ 2^T*v) :
    run x t+1 ≤ 2^(T-t)*3^(odds x t)*v := by
  induction t with
  | zero => simpa [odds,run] using h
  | succ t ih =>
    have w := ih (by omega)
    rw [show T-t = (T-(t+1))+1 by omega,Nat.pow_succ',Nat.mul_assoc 2 _ (3^(odds x t)),
      Nat.mul_assoc 2] at w
    rw [run_add x t,odds_add x t,run,run,odds,odds,Nat.add_zero,Nat.pow_add,
      ← Nat.mul_assoc,Nat.mul_right_comm _ _ v]
    by_cases q : run x t%2 = 0
    · rw [q,Nat.pow_zero]; unfold step; split <;> omega
    rw [show run x t%2 = 1 by omega,Nat.pow_one]
    unfold step; split <;> omega

theorem below (x v T t c : Nat) (l : t ≤ T) (h : 2^T*v < c*(x+1)) :
    2^(T-t)*3^(odds x t)*v < c*(run x t+1) := by
  induction t with
  | zero => simpa [odds,run] using h
  | succ t ih =>
    have w := ih (by omega)
    rw [show T-t = (T-(t+1))+1 by omega,Nat.pow_succ',Nat.mul_assoc 2 _ (3^(odds x t)),
      Nat.mul_assoc 2] at w
    rw [run_add x t,odds_add x t,run,run,odds,odds,Nat.add_zero,Nat.pow_add,
      ← Nat.mul_assoc,Nat.mul_right_comm _ _ v]
    have f : (run x t+1)*3^(run x t%2) ≤ 2*(step (run x t)+1) := by
      by_cases q : run x t%2 = 0
      · rw [q,Nat.pow_zero]; unfold step; split <;> omega
      rw [show run x t%2 = 1 by omega,Nat.pow_one]
      unfold step; split <;> omega
    have e := Nat.mul_lt_mul_of_pos_right w (Nat.pow_pos (by decide : 0 < 3) (n:=run x t%2))
    have r := Nat.mul_le_mul_left c f
    rw [Nat.mul_assoc,Nat.mul_assoc c] at e
    rw [Nat.mul_left_comm c 2] at r
    simp only [Nat.add_zero]
    omega

variable {a i j m T s t M : Nat}

theorem right_side (p : 0 < m) (h : 3^a*m+1 = 2^T*M) (l : t ≤ T) (r : a ≤ j) :
    3^a*(run (top m j) t+1) ≤ slope T m j t*M := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le r
  have e : top m (a+d)+1 ≤ 2^T*(3^d*M) := by
    unfold top
    rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) p),
      Nat.mul_left_comm,← h,Nat.pow_add,Nat.mul_comm (3^a),Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_succ _)
  apply Nat.le_trans (Nat.mul_le_mul_left (3^a) (above _ _ _ _ l e))
  unfold slope
  simp only [Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

theorem left_side (o : m%2 = 1) (h : 3^a*m+1 = 2^T*M)
    (l : s+1 ≤ T) (r : i < a) :
    slope T m i (s+1)*M < 3^a*(run (top m i) (s+1)+1) := by
  have u : 3^i*m%2 = 1 := by rw [Nat.mul_mod,odd_pow,o]
  have e : 2*(step (top m i)+1) = 3^i*m+1 := by
    unfold top step; split <;> omega
  have b : 2^(T-1)*(3^i*M) < 3^a*(step (top m i)+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2)
    rw [← Nat.mul_assoc,← Nat.pow_succ',show (T-1).succ = T by omega,
      Nat.mul_left_comm,← h,Nat.mul_left_comm 2 (3^a),e,
      Nat.mul_add,Nat.mul_add (3^a),Nat.mul_one,Nat.mul_one,Nat.mul_left_comm]
    exact Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide) r) _
  have g := below _ _ _ s _ (by omega : s ≤ T-1) b
  unfold slope
  rw [run,odds,show top m i%2 = 0 by unfold top; omega,Nat.zero_add,Nat.pow_add]
  rw [show T-1-s = T-(s+1) by omega] at g
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) g

theorem separate (p : 0 < m) (o : m%2 = 1) (h : 3^a*m+1 = 2^T*M)
    (large : 6^T ≤ m) (r : i < a) (q : a ≤ j) (l : s ≤ T) (v : t ≤ T) :
    run (top m i) s ≠ run (top m j) t := by
  intro hit
  obtain ⟨e,le,f⟩ := scale i p large l
  obtain ⟨d,ld,g⟩ := scale j p large v
  rw [hit] at f
  have eq : slope T m i s = slope T m j t := by
    rcases Nat.lt_trichotomy (slope T m i s) (slope T m j t) with b|b|b
    · have w := Nat.mul_le_mul_right m b
      rw [Nat.succ_mul] at w
      omega
    · exact b
    have w := Nat.mul_le_mul_right m b
    rw [Nat.succ_mul] at w
    omega
  cases s with
  | zero =>
    unfold slope at eq
    rw [odds,Nat.add_zero,Nat.sub_zero] at eq
    obtain ⟨k,w⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j+odds (top m j) t by omega)
    rw [w,Nat.add_assoc,Nat.pow_add, Nat.mul_left_comm (2^(T-t)),
      Nat.mul_comm (2^T)] at eq
    have z := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) eq
    rw [Nat.pow_add,Nat.pow_one,Nat.mul_left_comm] at z
    exact Progressions.pow_unit T (by omega)
  | succ s =>
    have w := left_side o h l r
    rw [hit,eq] at w
    exact Nat.not_lt_of_ge (right_side p h v q) w

theorem barrier (a T B : Nat) :
    ∃ m ≥ B, m%2 = 1 ∧ ∀ i < a, ∀ j ≥ a, ∀ s ≤ T, ∀ t ≤ T,
      run (top m i) s ≠ run (top m j) t := by
  let K := T+1
  obtain ⟨d,p,e⟩ := Progressions.period (2^K) (3^a) (Nat.pow_pos (by decide))
    (((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _)
  let r := 2^K*(B+6^K+2)-1
  let m := (3^a)^(d-1)*r
  have w : 0 < 2^K := Nat.pow_pos (by decide)
  have six : 0 < 6^K := Nat.pow_pos (by decide)
  have b : B+6^K+2 ≤ 2^K*(B+6^K+2) := Nat.le_mul_of_pos_left _ w
  have big : r ≤ m := Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.pow_pos (by decide)))
  have g : Progressions.EqMod (2^K) (3^a*m+1) (r+1) := by
    unfold m
    rw [← Nat.mul_assoc,← Nat.pow_succ',show (d-1).succ = d by omega]
    simpa using (e.mul (Progressions.EqMod.refl r)).add (Progressions.EqMod.refl 1)
  have h : 2^K ∣ 3^a*m+1 := by
    apply Nat.dvd_of_mod_eq_zero
    unfold Progressions.EqMod at g
    rw [g,show r+1 = 2^K*(B+6^K+2) by unfold r; omega,Nat.mul_mod_right]
  have even := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2
    (show 1 ≤ K by unfold K; omega)) h)
  change (3^a*m+1)%2 = 0 at even
  rw [Nat.add_mod,Nat.mul_mod,odd_pow] at even
  have o : m%2 = 1 := by omega
  obtain ⟨M,eq⟩ := h
  have ht : T ≤ K := by unfold K; omega
  unfold r at big
  exact ⟨m,by omega,o,fun _ l _ v _ u _ z =>
    separate (by omega) o eq (by omega) l v (Nat.le_trans u ht) (Nat.le_trans z ht)⟩


theorem coarse (x s : Nat) : run x s+1 ≤ 2^s*(x+1) := by
  induction s with
  | zero => simp [run]
  | succ s ih =>
    rw [run_add x s,run,run,Nat.pow_succ',Nat.mul_assoc]
    unfold step; split <;> omega

theorem across (p : 0 < m) (o : m%2 = 1) (h : 2^T ∣ 3^a*m+1)
    (big : 4*T < a) (r : i < a) (q : a ≤ j) (l : s ≤ T) (v : t ≤ T) :
    run (top m i) s ≠ run (top m j) t := by
  let L := 2*T
  by_cases e : L ≤ i
  · have w (b : Nat) (u : L ≤ b) : 3^(b-L)*(3^L*m) = 3^b*m := by
      rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel u]
    have f (b : Nat) (u : L ≤ b) : top (3^L*m) (b-L) = top m b := by
      unfold top; rw [w b u]
    rw [← f _ e,← f j (by omega)]
    rw [← w a (by omega)] at h
    obtain ⟨M,g⟩ := h
    have d : 6^T ≤ 3^L*m := by
      apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ p)
      unfold L
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide) T
    have z : 3^L*m%2 = 1 := by rw [Nat.mul_mod,odd_pow,o]
    exact separate (by omega) z g d (by omega) (by omega) l v
  intro hit
  have up := coarse (top m i) s
  rw [hit] at up
  have low := Forest.input_bound (top m j) t
  have u := Nat.mul_le_mul_left (2^t) up
  have d : top m j+1 ≤ 2^t*(2^s*(top m i+1)) := by
    rw [Nat.mul_add,Nat.mul_one] at u
    have := Nat.pow_pos (by decide : 0 < 2) (n:=t)
    omega
  unfold top at d
  rw [Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) p),
    Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) p),
    ← Nat.mul_assoc,← Nat.pow_add,← Nat.mul_assoc] at d
  have b := Nat.le_of_mul_le_mul_right d p
  have c := Nat.mul_le_mul_right (3^i) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (t+s))
  rw [← Nat.pow_add] at c
  have g : t+s+i < j := by unfold L at e; omega
  exact Nat.not_lt_of_ge (Nat.le_trans b c) (Nat.pow_lt_pow_right (by decide) g)

/-- Even for a fixed cofactor, a bounded search after the rises
cannot join the whole sequence by chaining together meetings. -/
theorem frequent (m T B : Nat) (r : m%8 = 5 ∨ m%8 = 7) (b : 4*T < B) :
    ∃ a, B ≤ a ∧ a ≤ B+2*2^T ∧ ∀ i < a, ∀ j ≥ a, ∀ s ≤ T, ∀ t ≤ T,
      run (top m i) s ≠ run (top m j) t := by
  have p : 0 < m := by omega
  have o : m%2 = 1 := by omega
  have start : ∃ k, B ≤ k ∧ k ≤ B+1 ∧ 3^k*m%8 = 7 := by
    have pair (e : Nat) : 3^e*m%8 = 5 ∨ 3^e*m%8 = 7 := by
      induction e with
      | zero => simpa using r
      | succ e ih =>
        rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_mod]
        rcases ih with g|g <;> rw [g] <;> decide
    rcases pair B with f|f
    · exact ⟨B+1,by omega,by omega,by rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_mod,f]⟩
    exact ⟨B,by omega,by omega,f⟩
  obtain ⟨k,l,u,e⟩ := start
  have w : 0 < 2^T := Nat.pow_pos (by decide)
  have f : Progressions.EqMod 8 (3^k*m) (8*2^T-1) := by
    unfold Progressions.EqMod
    omega
  obtain ⟨d,h,g⟩ := Ladders.steer T _ _ (by omega) f
  have v : 2^T ∣ 3^(2*d+k)*m+1 := by
    have z := g.weaken (Nat.dvd_mul_left _ 8)
    unfold Progressions.EqMod at z
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.pow_add,Nat.pow_mul,Nat.mul_assoc,Nat.add_mod,
      show 3^2 = 9 by decide,z,← Nat.add_mod, Nat.sub_add_cancel (by omega : 1 ≤ 8*2^T),
      Nat.mul_mod_left]
  exact ⟨2*d+k,by omega,by omega,fun _ i _ j _ s _ t =>
    across p o v (by omega) i j s t⟩

end Collatz.Cut
