import Collatz.TurnDeadline
import Collatz.WideVisits

/-! A repeated prime on the observations that change at a step. -/
namespace Collatz.TurnHits
open Classical

variable {x t p : Nat}

def Reuse (x t : Nat) :=
  ∃ i j p, i < j ∧ j < t ∧ (p=5 ∨ p=7 ∨ p=11) ∧
    p ∣ target (run x i) ∧ p ∣ target (run x j)

noncomputable def unused (x t p : Nat) :=
  if ∀ i < t, ¬p ∣ target (run x i) then 1 else 0

private theorem update (no : ¬Reuse x (t+1)) (ok : p=5 ∨ p=7 ∨ p=11) :
    unused x (t+1) p + (if p ∣ target (run x t) then 1 else 0) = unused x t p := by
  unfold unused
  by_cases a : p ∣ target (run x t)
  · have u : ∀ i < t, ¬p ∣ target (run x i) :=
      fun i l h => no ⟨i,t,p,l,by omega,ok,h,a⟩
    rw [ite_eq_right (fun g => g t (by omega) a),ite_eq_left a,ite_eq_left u]
  have e : (∀ i < t+1, ¬p ∣ target (run x i)) ↔ ∀ i < t, ¬p ∣ target (run x i) := by
    refine ⟨fun h i l => h i (by omega),fun h i l => ?_⟩
    by_cases b : i=t
    · exact b.symm ▸ a
    exact h i (by omega)
  simp [e,a]

private theorem prior (no : ¬Reuse x (t+1)) : ¬Reuse x t := by
  rintro ⟨i,j,p,a,b,c,d,e⟩
  exact no ⟨i,j,p,a,by omega,c,d,e⟩

private theorem scarce (no : ¬Reuse x t) :
    count x t + unused x t 5 + unused x t 7 + unused x t 11 ≤ 3 := by
  induction t with
  | zero => simp [count,unused]
  | succ t ih =>
    have := ih (prior no)
    have a := update (p:=5) no (by decide)
    have b := update (p:=7) no (by decide)
    have c := update (p:=11) no (by decide)
    rw [count]
    unfold hit
    split at a <;> split at b <;> split at c <;> split <;> omega

private theorem terminal (a : carry (run x t) ≠ 1) (b : 0 < streak x t) :
    7 ∣ target (run x t) := by
  have v := Nat.dvd_trans (Nat.dvd_mul_right ..) (power x t b)
  have w := Nat.dvd_trans (by decide : 7 ∣ 77) v
  unfold carry at a
  unfold target
  rw [ite_eq_left (show run x t % 2 = 0 by split at a <;> omega)]
  exact w

private theorem single (no : ¬Reuse x t) (h : 0 < paid x t) :
    ∃ i < t, paid x i = 0 ∧ paid x t = streak x i ∧ 7 ∣ target (run x i) := by
  induction t with
  | zero => simp [paid] at h
  | succ t ih =>
    rw [paid] at h ⊢
    by_cases c : carry (run x t) = 1
    · rw [ite_eq_left c] at h ⊢
      obtain ⟨i,l,a,b,d⟩ := ih (prior no) (by omega)
      exact ⟨i,by omega,a,by omega,d⟩
    rw [ite_eq_right c] at h ⊢
    by_cases z : hit (run x t)*streak x t = 0
    · obtain ⟨i,l,a,b,d⟩ := ih (prior no) (by omega)
      exact ⟨i,by omega,a,by omega,d⟩
    have a : hit (run x t) = 1 := by
      unfold hit at z ⊢
      split <;> simp_all
    rw [a,Nat.one_mul] at z ⊢
    have v := terminal c (by omega : 0 < streak x t)
    have b : paid x t = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro g
      obtain ⟨i,l,_,_,w⟩ := ih (prior no) g
      exact no ⟨i,t,7,l,by omega,by decide,w,v⟩
    exact ⟨t,by omega,b,by omega,v⟩

theorem short (large : 32 ≤ x) (floor : ∀ i, x ≤ run x i)
    (pt : 0 < t) (ret : run x t = x) (no : ¬Reuse x t) :
    6*t ≤ 25*x.log2 + 1450 := by
  have h (i : Nat) : 32 ≤ run x i := Nat.le_trans large (floor i)
  have r := SmallHits.rate (fun i (_ : i<t) => h i) (by omega) (by omega)
  have z : streak x t = 0 := by
    cases t with
    | zero => rfl
    | succ t =>
      have := floor t
      rw [run_add] at ret
      change step (run x t) = x at ret
      rw [streak]
      unfold step at ret
      have e : run x t % 2 = 0 := by split at ret <;> omega
      simp [carry,e]
  have b := budget x t
  rw [ret,z] at b
  have := scarce no
  by_cases d : 0 < paid x t
  · obtain ⟨i,l,a,e,_⟩ := single no d
    have v := (expenses (fun j (_ : j<i) => h j) (by omega)).2
    have w : count x i ≤ count x t := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
      rw [count_add]; omega
    unfold allowance at v
    omega
  omega

open Range Range.Nineteen PowerBracket

private theorem floor_size (big : 2 < x) (pt : 0 < t) (ret : run x t = x) :
    65536 ≤ x := by
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨i,h⟩ := hits x (descentOK_sound _ _ small_65536 x (by omega) low)
  exact Nat.not_lt_of_ge (cycle_trivial x t i pt ret h) big

set_option exponentiation.threshold 900 in
theorem finite_reuse (big : 2 < x) (floor : ∀ i, x ≤ run x i)
    (pt : 0 < t) (ret : run x t = x) (small : t ≤ 2^257) : Reuse x t := by
  apply Classical.byContradiction
  intro no
  have large := floor_size big pt ret
  have px : 0 < x := by omega
  have a := short (by omega) floor pt ret no
  have b := Nat.log2_self_le (Nat.ne_of_gt px)
  have w := ceiling px floor pt ret (by decide) (by decide) small
    (certificate (by decide) (by decide) (by decide) wide_test)
  have l : x.log2 < 800 := by
    apply Nat.lt_of_not_ge
    intro g
    have := Nat.pow_le_pow_right (by decide : 0 < 2) g
    omega
  have u := ceiling px floor pt ret (by decide) (by decide) (T:=8192) (by omega)
    (certificate (by decide) (by decide) (by decide) low_test)
  have k : x.log2 < 44 := by
    apply Nat.lt_of_not_ge
    intro g
    have := Nat.pow_le_pow_right (by decide : 0 < 2) g
    omega
  exact Nat.not_le_of_lt big (no_short_cycles x t px pt (by omega) ret)

private theorem exp_bound (j : Nat) (h : 20 ≤ j) : 400*(j+1)+1450 ≤ 2^j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases v : 20 ≤ j
    · have := ih v
      rw [Nat.pow_succ]
      omega
    have : j = 19 := by omega
    subst j
    decide

set_option exponentiation.threshold 300 in
theorem reuse (big : 2 < x) (floor : ∀ i, x ≤ run x i)
    (pt : 0 < t) (ret : run x t = x) (ext : LogBound) : Reuse x t := by
  by_cases small : t ≤ 2^257
  · exact finite_reuse big floor pt ret small
  apply Classical.byContradiction
  intro no
  have large := floor_size big pt ret
  have a := short (by omega) floor pt ret no
  have b := tall_min large floor ret (by omega) ext
  have u := Nat.le_trans b (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=t))) 16)
  rw [← Nat.pow_mul] at u
  have v := Nat.le_trans (Nat.log2_self_le (by omega : x ≠ 0)) u
  have k : x.log2 ≤ (t.log2+1)*16 :=
    Nat.le_of_not_gt fun g => Nat.not_lt_of_ge v (Nat.pow_lt_pow_right (by decide) g)
  have z := exp_bound t.log2 ((Nat.le_log2 (by omega)).mpr (by omega))
  have := Nat.log2_self_le (by omega : t ≠ 0)
  omega

theorem escape_reuse (esc : Escapes x) (long : 7*(5*x.log2+74) ≤ t) : Reuse x t := by
  apply Classical.byContradiction
  intro no
  have a := escape_deadline esc t
  have b := scarce no
  have c : count x t = 0 ∨ count x t = 1 ∨ count x t = 2 ∨ count x t = 3 := by omega
  rcases c with h|h|h|h <;> rw [h] at a <;> omega

theorem Reuse.disappears (h : Reuse x t) :
    ∃ i j p, i+1 < j ∧ j < t ∧ (p=5 ∨ p=7 ∨ p=11) ∧
      p ∣ target (run x i) ∧ ¬ p ∣ run x (i+1) ∧ ¬ p ∣ run x (i+1)+1 ∧
      p ∣ target (run x j) := by
  obtain ⟨i,j,p,l,u,g,a,b⟩ := h
  have d : ¬ p ∣ run x (i+1) ∧ ¬ p ∣ run x (i+1)+1 := by
    rw [run_add]
    change ¬ p ∣ step (run x i) ∧ ¬ p ∣ step (run x i)+1
    unfold target at a
    unfold step
    rcases g with rfl|rfl|rfl <;> split at a <;> split <;> omega
  refine ⟨i,j,p,?_,u,g,a,d.1,d.2,b⟩
  apply Nat.lt_of_le_of_ne l
  intro e
  rw [← e] at b
  unfold target at b
  split at b
  · exact d.2 b
  exact d.1 b

end Collatz.TurnHits
