import Collatz.Family
import Collatz.Mirror

namespace Collatz.WindowSize

variable {n k H i j s r d e T B : Nat}

/-- The factor-three cross tests up to and including time H. -/
def Tests (y : Nat → Nat) (H : Nat) :=
  ∀ i j d e, i+d ≤ H → j+e ≤ H →
    (y (i+d))^e * (y j)^d ≤
      (3*y i)^e * (3*y (j+e))^d

def Fit (n H : Nat) := Tests (run n) H

theorem restrict (fit : Fit n H) (h : T ≤ H) : Fit n T := by
  intro i j d e a b
  exact fit i j d e (by omega) (by omega)

/-- Taking a common root when the two lengths are r*s and s. -/
theorem root (fit : Fit n H) (ps : 0 < s) (hi : i+r*s ≤ H) (hj : j+s ≤ H) :
    run n (i+r*s) * (run n j)^r ≤ (3*run n i) * (3*run n (j+s))^r := by
  apply (Nat.pow_le_pow_iff_left (Nat.ne_of_gt ps)).mp
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
  exact fit i j _ _ hi hj

theorem no_drop (fit : Fit n H) (hi : i+d ≤ H) (hj : j+e ≤ H)
    (rise : 3*run n i < run n (i+d)) : run n j ≤ 3*run n (j+e) := by
  apply Nat.le_of_not_gt
  intro drop
  have pd : d ≠ 0 := by
    intro z
    rw [z,Nat.add_zero] at rise
    omega
  have pe : e ≠ 0 := by
    intro z
    rw [z,Nat.add_zero] at drop
    omega
  exact Nat.not_lt_of_ge (fit i j d e hi hj)
    (Nat.mul_lt_mul_of_lt_of_lt (Nat.pow_lt_pow_left rise pe)
      (Nat.pow_lt_pow_left drop pd))

private theorem hit (h : hitsWithin n T = true) :
    ∃ t, t ≤ T ∧ run n t = 1 := by
  induction T generalizing n with
  | zero =>
    simp only [hitsWithin,beq_iff_eq] at h
    exact ⟨0,Nat.le_refl _,h⟩
  | succ T ih =>
    simp only [hitsWithin,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with a | b
    · exact ⟨0,Nat.zero_le _,a⟩
    obtain ⟨t,l,p⟩ := ih b
    exact ⟨t+1,by omega,p⟩

private theorem early (ok : smallOK B T = true) (p : 1 < n) (l : n < B) :
    ∃ t, 0 < t ∧ t ≤ T ∧ run n t = 1 := by
  simp only [smallOK,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq] at ok
  rcases ok n l with z | a
  · omega
  obtain ⟨t,b,c⟩ := hit a
  by_cases q : t = 0
  · rw [q] at c
    simp [run] at c
    omega
  exact ⟨t,by omega,b,c⟩

private theorem hit_bound (fit : Fit n H) (pn : 0 < n) (ps : 0 < s)
    (h : run n (i+s) = 1) (l : i+s+r*s ≤ H) :
    (run n i)^r ≤ 3 * 3^r := by
  have a := root (i:=i+s) (j:=i) (r:=r) fit ps l (by omega)
  rw [h,Nat.mul_one] at a
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (run_pos n _ pn)) a

theorem small_start (fit : Fit n H) (large : 2 < n) (small : n < 1024)
    (b : 160 ≤ H) (c : 16 ≤ n → 400 ≤ H) : False := by
  by_cases l : n < 16
  · by_cases eq : n = 3
    · rw [eq] at fit
      have u := hit_bound (i:=1) (s:=4) (r:=4) fit (by decide) (by decide) rfl (by omega)
      exact absurd u (by decide)
    obtain ⟨t,p,v,a⟩ := early (B:=16) (T:=20) (by decide) (by omega : 1 < n) l
    have u := hit_bound (i:=0) (r:=4) fit (by omega) p (by simpa using a) (by omega)
    have w : 4^4 ≤ (run n 0)^4 := Nat.pow_le_pow_left (by simp [run]; omega) _
    omega
  obtain ⟨t,p,v,a⟩ := early small_1024 (by omega : 1 < n) small
  have := c (by omega)
  have u := hit_bound (i:=0) (r:=1) fit (by omega) p (by simpa using a) (by omega)
  simp [run] at u
  omega

private theorem drop_time (x : Nat) (h : dropsW n x T = true) :
    ∃ t, t ≤ T ∧ run x t < n := by
  induction T generalizing x with
  | zero =>
    simp only [dropsW,decide_eq_true_eq] at h
    exact ⟨0,Nat.le_refl _,h⟩
  | succ T ih =>
    simp only [dropsW,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with a | b
    · exact ⟨0,Nat.zero_le _,a⟩
    obtain ⟨t,l,p⟩ := ih _ b
    exact ⟨t+1,by omega,p⟩

private theorem next_visit (p : 0 < n) (l : n < 65536) :
    ∃ t, 0 < t ∧ t ≤ 300 ∧ run n t ≤ n := by
  have ok := small_65536
  simp only [descentOK,List.all_eq_true,List.mem_range,Bool.or_eq_true,
    decide_eq_true_eq] at ok
  rcases ok n l with a | b
  · rw [show n = 1 by omega]
    exact ⟨2,by decide,by decide,by decide⟩
  obtain ⟨t,c,d⟩ := drop_time _ b
  refine ⟨t,?_,c,Nat.le_of_lt d⟩
  apply Nat.pos_of_ne_zero
  intro z
  rw [z] at d
  exact Nat.lt_irrefl n d

/-- Every interval of 301 consecutive times includes a value at most n. -/
theorem revisit (p : 0 < n) (l : n < 65536) (s : Nat) :
    ∃ j, s ≤ j ∧ j ≤ s+300 ∧ run n j ≤ n := by
  induction s with
  | zero => exact ⟨0,Nat.le_refl _,by decide,Nat.le_refl _⟩
  | succ s ih =>
    obtain ⟨j,a,b,c⟩ := ih
    rcases Nat.eq_or_lt_of_le a with h | h
    · obtain ⟨t,u,v,w⟩ := next_visit (run_pos n j p) (by omega)
      exact ⟨j+t,by omega,by omega,by rw [run_add]; omega⟩
    exact ⟨j,by omega,by omega,c⟩

theorem rise_size (fit : Fit n H) (pn : 0 < n) (l : s+300 ≤ H)
    (rise : 3*n < run n s) : 65536 ≤ n := by
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨j,a,b,c⟩ := revisit pn bad s
  obtain ⟨t,h⟩ := Nat.exists_eq_add_of_le a
  have u := no_drop (i:=0) (d:=s) (j:=s) (e:=t) fit (by omega) (by omega)
    (by rw [Nat.zero_add]; exact rise)
  rw [← h] at u
  omega

theorem floor_power (fit : Fit n H) (pn : 0 < n) (l : 16*s ≤ H) :
    n^15 ≤ 3^17 * (run n s)^16 := by
  by_cases z : s = 0
  · rw [z,run]
    exact Nat.le_trans (Nat.pow_le_pow_right pn (by decide : 15 ≤ 16))
      (Nat.le_mul_of_pos_left _ (by decide))
  have a := root (i:=0) (j:=0) (r:=16) fit (by omega : 0 < s) (by omega) (by omega)
  simp only [Nat.zero_add,run] at a
  have b := Nat.le_trans (Nat.le_mul_of_pos_left _ (run_pos n _ pn)) a
  rw [Nat.mul_pow,Nat.pow_succ n 15,Nat.mul_comm (n^15)] at b
  apply Nat.le_of_mul_le_mul_left _ pn
  exact Nat.le_trans b (Nat.le_of_eq (by rw [Nat.pow_succ 3 16]; ac_rfl))

private theorem high_floor (hk : 11 ≤ k) :
    3^17*(k+2)^32 < (2^(k-1))^15 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  induction t with
  | zero => decide
  | succ t ih =>
    let a := 11+t
    have h : 4*(a+1+2) ≤ 5*(a+2) := by unfold a; omega
    have g := Nat.pow_le_pow_left h 32
    rw [Nat.mul_pow,Nat.mul_pow] at g
    have f : 5^32 < 4^32 * 2^15 := by decide
    have z := Nat.mul_lt_mul_of_lt_of_lt f (ih (by omega))
    apply Nat.lt_of_mul_lt_mul_left (show 4^32*(3^17*(a+1+2)^32) <
      4^32*(2^(a+1-1))^15 from ?_)
    rw [show a+1-1 = (a-1)+1 by unfold a; omega,Nat.pow_succ 2 (a-1),Nat.mul_pow]
    rw [Nat.mul_left_comm (4^32) (3^17)]
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ g)
    rw [Nat.mul_left_comm (3^17) (5^32),Nat.mul_comm ((2^(a-1))^15) (2^15),
      ← Nat.mul_assoc (4^32)]
    exact z

theorem budget (hk : 17 ≤ k) : (2*(15*k+14)+1)*(3*k+2) ≤ 2^(k-1) := by
  have a : 2*(15*k+14)+1 ≤ 32*k := by omega
  have b : 3*k+2 ≤ 4*k := by omega
  apply Nat.le_trans (Nat.mul_le_mul a b)
  rw [show 32*k*(4*k) = 128*k^2 by
    rw [show (128:Nat) = 32*4 by decide,Nat.pow_two]; ac_rfl]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  induction t with
  | zero => decide
  | succ t ih =>
    have h : 4*(17+t+1) ≤ 5*(17+t) := by omega
    have g := Nat.pow_le_pow_left h 2
    rw [Nat.mul_pow,Nat.mul_pow] at g
    rw [show 17+t.succ-1 = (17+t-1)+1 by omega,Nat.pow_succ 2 (17+t-1)]
    have u := ih (by omega) (by omega) (by omega)
    rw [Nat.add_assoc 17 t 1] at g
    omega

/-- Size alternatives for a passing window on a k-bit start above two. -/
theorem sizes (big : 2 < n) (low : 2^(k-1) ≤ n) (high : n < 2^k)
    (horizon : 80*k ≤ H) (fit : Fit n H) :
    11 ≤ k ∧
    ((∀ s, s ≤ 4*k+10 → (k+2)^2 ≤ run n s ∧ run n s < 2^(k+2)) ∨
     (17 ≤ k ∧ (∀ s, s ≤ H → n ≤ 3*run n s) ∧
       (2*(15*k+14)+1)*(3*k+2) ≤ n)) := by
  have two : 2 ≤ k := by
    apply Nat.le_of_not_gt
    intro l
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 1 by omega)
    omega
  have pk : 11 ≤ k := by
    apply Nat.le_of_not_gt
    intro l
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 10 by omega)
    apply small_start fit big (by omega) (by omega)
    intro a
    by_cases q : k ≤ 4
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) q
      omega
    omega
  refine ⟨pk,?_⟩
  by_cases flat : ∀ s, s ≤ 4*k+10 → run n s ≤ 3*n
  · apply Or.inl
    intro s l
    have a := flat s l
    refine ⟨?_,by rw [Nat.pow_add]; omega⟩
    apply Nat.le_of_not_gt
    intro bad
    have b := floor_power (s:=s) fit (by omega) (by omega)
    have c := Nat.pow_le_pow_left (Nat.le_of_lt bad) 16
    rw [← Nat.pow_mul] at c
    have f := Nat.lt_of_lt_of_le (high_floor pk) (Nat.pow_le_pow_left low 15)
    exact Nat.not_lt_of_ge (Nat.le_trans b (Nat.mul_le_mul_left _ c)) f
  apply Or.inr
  have z : ∃ s, s ≤ 4*k+10 ∧ 3*n < run n s := by
    apply Classical.byContradiction
    intro h
    apply flat
    intro s l
    exact Nat.le_of_not_gt (fun a => h ⟨s,l,a⟩)
  obtain ⟨s,l,rise⟩ := z
  have large := rise_size fit (by omega) (by omega) rise
  have q : 17 ≤ k := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 16 by omega)
    omega
  refine ⟨q,?_,Nat.le_trans (budget q) low⟩
  intro t l
  have g := no_drop (i:=0) (j:=0) (d:=s) (e:=t) fit (by omega) (by omega)
    (by rw [Nat.zero_add]; exact rise)
  rw [Nat.zero_add] at g; exact g

private theorem in_band (y : Nat → Nat) (band : ∀ i, 5 ≤ y i ∧ y i ≤ 10) :
    Tests y H := by
  intro i j d e _ _
  have := band i
  have := band j
  have := band (i+d)
  have := band (j+e)
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)

/-- Both adversaries pass every test at a three-bit start. -/
theorem controls (H : Nat) :
    Tests (Mirror.run 5) H ∧ Tests (Family.runB 5 5) H := by
  have m (i : Nat) : (5 ≤ Mirror.run 5 i ∧ Mirror.run 5 i ≤ 10) ∧
      (5 ≤ Mirror.run 7 i ∧ Mirror.run 7 i ≤ 10) ∧
      (5 ≤ Mirror.run 10 i ∧ Mirror.run 10 i ≤ 10) := by
    induction i with
    | zero => decide
    | succ i ih => exact ⟨ih.2.1,ih.2.2,ih.1⟩
  have a (i : Nat) : (5 ≤ Family.runB 5 5 i ∧ Family.runB 5 5 i ≤ 10) ∧
      (5 ≤ Family.runB 5 10 i ∧ Family.runB 5 10 i ≤ 10) := by
    induction i with
    | zero => decide
    | succ i ih => exact ⟨ih.2,ih.1⟩
  exact ⟨in_band _ (fun i => (m i).1),in_band _ (fun i => (a i).1)⟩

end Collatz.WindowSize
