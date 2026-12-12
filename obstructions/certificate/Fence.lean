import obstructions.certificate.Certificate
import obstructions.least.Gaps

/-!
Test local reuse of old orbits when extending a distribution certificate.
Use both binary and ternary restrictions on the new target.
-/
namespace Collatz.Fence
open Horizon Distribution

theorem upper_multiple (y d q : Nat) (l : y ≤ 2^d*q) :
    run y d ≤ 3^odds y d * q := by
  induction d generalizing y q with
  | zero => simpa [run,odds] using l
  | succ d ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at l
    rw [run,odds]
    by_cases h : y%2=0
    · rw [h,Nat.zero_add]
      exact ih _ _ (by unfold step; split <;> omega)
    rw [show y%2=1 by omega,Nat.add_comm 1,Nat.pow_succ,Nat.mul_assoc]
    exact ih _ _ (by rw [Nat.mul_left_comm]; unfold step; split <;> omega)

theorem sandwich (z t : Nat) :
    3^odds z t*z ≤ 2^t*(run z t+1) ∧
    2^t*(run z t+1) ≤ 3^odds z t*z + 3^t := by
  induction t with
  | zero => simp [run,odds]
  | succ t ih =>
    rw [run_add z t,odds_add z t,run,run,odds,odds,Nat.add_zero,
      Nat.pow_succ 2, Nat.mul_assoc,Nat.pow_add,Nat.pow_succ 3 t]
    by_cases h : run z t%2=0
    · rw [h,Nat.pow_zero,Nat.mul_one,
        show 2*(step (run z t)+1) = (run z t+1)+1 by unfold step; split <;> omega,
        Nat.mul_add _ (run z t+1),Nat.mul_one]
      have := Nat.pow_le_pow_left (by decide : 2≤3) t
      have := Nat.pow_pos (by decide : 0<2) (n:=t)
      omega
    rw [show run z t%2=1 by omega,Nat.pow_one,
      show 2*(step (run z t)+1) = 3*(run z t+1) by unfold step; split <;> omega,
      Nat.mul_left_comm,Nat.mul_right_comm (3^(odds z t))]
    omega

theorem one_rate (d : Nat) : 2*3^odds 1 d ≤ 3*2^d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    match d with
    | 0 => decide
    | 1 => decide
    | d+2 =>
      rw [Nat.add_comm d 2,odds_add,show run 1 2=1 by rfl,show odds 1 2=1 by rfl,
        Nat.pow_add,Nat.pow_add]
      have := ih d (by omega)
      omega


theorem rate {v d t B : Nat} (le : B≤3^t) (p : 0<v)
    (l : B*run v d ≤ 3^t*3) :
    2*(B*3^odds v d) ≤ 3*(3^t*2^d) := by
  by_cases h : v=1
  · subst v
    have w := Nat.mul_le_mul le (one_rate d)
    rw [Nat.mul_left_comm _ 2, Nat.mul_left_comm (3^t) 3] at w
    exact w
  have g : 3^odds v d * 2 ≤ 2^d*run v d := by
    have w := cycle_eq v d
    obtain ⟨c,e,_⟩ := w
    rw [e]
    exact Nat.le_add_right_of_le (Nat.mul_le_mul_left _ (by omega))
  have w := Nat.le_trans (Nat.mul_le_mul_left (B) g)
    (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left (2^d) l)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ = B*(3^odds v d*2)))
    (Nat.le_trans w (Nat.le_of_eq (by ac_rfl)))

/-- If y meets the rising input at a later clock, transport y down by
an integral number of binary periods. The residual input must be positive. -/
theorem later_hit {x y d t : Nat}
    (l : 3^d ∣ x-2) (p : 2≤x)
    (e : 2^t*(run (run y d) t+1)=3^t*(x+1)) :
    2*(x-2) < 3*y := by
  let A := 3^t
  let B := 3^odds (run y d) t
  let C := 3^odds y d
  have pa : 0<A := Nat.pow_pos (by decide)
  have div : B*C ∣ A*(x-2) := Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (odds_le ..))
    (Nat.dvd_trans (Nat.pow_dvd_pow _ (odds_le ..)) l)
  obtain ⟨q,hq⟩ := div
  have r : 2^d*q < y := by
    apply Nat.lt_of_not_ge
    intro w
    have g := Nat.mul_le_mul_left B (upper_multiple y d q w)
    change B * run y d ≤ B*(C*q) at g
    rw [← Nat.mul_assoc,← hq] at g
    have u := (sandwich (run y d) t).2
    rw [e,show x+1=x-2+3 by omega,Nat.mul_add] at u
    change A*(x-2)+A*3 ≤ B*run y d+A at u
    omega
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt r)
  have pos : 0<v := by omega
  have eq : run y d = run v d + C*q := by
    unfold C
    rw [show y=v+2^d*q by omega,Horizon.shift_odds,affine]
  have u := (sandwich (run y d) t).1
  rw [e,show x+1=x-2+3 by omega,Nat.mul_add] at u
  change B*run y d ≤ A*(x-2)+A*3 at u
  rw [eq,Nat.mul_add,← Nat.mul_assoc B C,← hq] at u
  have c : C = 3^odds v d := by unfold C; rw [show y=v+2^d*q by omega,Horizon.shift_odds]
  have a : 2*(B*C) ≤ 3*(A*2^d) := by
    rw [c]
    apply rate (Nat.pow_le_pow_right (by decide) (odds_le ..)) pos
    rw [Nat.add_comm (A*(x-2))] at u
    exact Nat.le_of_add_le_add_right u
  apply Nat.lt_of_mul_lt_mul_left (a:=A)
  rw [Nat.mul_left_comm A 2,hq,Nat.mul_left_comm A 3]
  have w := Nat.mul_le_mul_right q a
  rw [Nat.mul_assoc 2,Nat.mul_assoc 3,Nat.mul_assoc A] at w
  exact Nat.lt_of_le_of_lt w (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left r pa) (by decide))

theorem isolated {T N i : Nat} (lo : 3*N ≤ i) (a : 2^T ∣ i+1) (b : 3^T ∣ i)
    (y t s : Nat) (small : y ≤ 6*N) (lt : t ≤ T) (ls : s ≤ T) :
    run (3*i+2) t ≠ run y s := by
  intro eq
  have rise := Gaps.rise (X:=3*i+3) (K:=T) (by
    obtain ⟨z,hz⟩ := a
    exact ⟨3*z,by rw [show 3*i+3=3*(i+1) by omega,hz]; ac_rfl⟩) (by omega) t lt
  rw [show 3*i+3-1=3*i+2 by omega,eq] at rise
  by_cases q : t ≤ s
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le q
    rw [Nat.add_comm t d,run_add] at rise
    have div : 3^d ∣ 3*i+2-2 := by
      rw [Nat.add_sub_cancel]
      obtain ⟨r,w⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show d≤T by omega)) b
      exact ⟨3*r,by rw [w]; ac_rfl⟩
    have := later_hit (x:=3*i+2) div (by omega) rise
    omega
  · have h : 2^s*(run y s+1) ≤ 3^s*(y+1) := by
      rw [Nat.mul_add _ y,Nat.mul_one]
      exact Nat.le_trans (sandwich y s).2 (Nat.add_le_add_right
        (Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide) (odds_le y s))) _)
    have w := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 2≤3) (t-s)) h
    rw [← Nat.mul_assoc,← Nat.mul_assoc (3^_),← Nat.pow_add,← Nat.pow_add,
      Nat.sub_add_cancel (by omega),rise] at w
    have := Nat.le_of_mul_le_mul_left w (Nat.pow_pos (by decide))
    omega

theorem seed (T : Nat) :
    ∃ r, r < 6^T ∧ ∀ j, 2^T ∣ r+6^T*j+1 ∧ 3^T ∣ r+6^T*j := by
  obtain ⟨j,p,h⟩ := Progressions.period (2^T) (3^T) (Nat.pow_pos (by decide))
    (((by decide : Nat.Coprime 2 3).pow_right T).pow_left T)
  let v := (3^T)^j*(2^T-1)
  have u : 2^T ∣ v+1 := Nat.dvd_of_mod_eq_zero (by
    unfold v
    unfold Progressions.EqMod at h
    rw [Nat.add_mod,Nat.mul_mod,h,←Nat.mul_mod,←Nat.add_mod,Nat.one_mul,
      Nat.sub_add_cancel (Nat.pow_pos (by decide)),Nat.mod_self])
  have w : 3^T ∣ v := Nat.dvd_trans (show 3^T ∣ (3^T)^j by simpa using Nat.pow_dvd_pow (3^T) (show 1 ≤ j from p)) (Nat.dvd_mul_right ..)
  have e : 6^T = 2^T*3^T := by rw [← Nat.mul_pow]
  have m : 2^T ∣ 6^T := e ▸ Nat.dvd_mul_right ..
  have n : 3^T ∣ 6^T := e ▸ Nat.dvd_mul_left ..
  refine ⟨v%6^T,Nat.mod_lt _ (Nat.pow_pos (by decide)),fun z => ?_⟩
  constructor
  · rw [Nat.add_right_comm]
    refine Nat.dvd_add (Nat.dvd_of_mod_eq_zero ?_) (Nat.dvd_trans m (Nat.dvd_mul_right ..))
    rw [Nat.add_mod,Nat.mod_mod_of_dvd _ m,← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd u
  · refine Nat.dvd_add (Nat.dvd_of_mod_eq_zero ?_) (Nat.dvd_trans n (Nat.dvd_mul_right ..))
    rw [Nat.mod_mod_of_dvd _ n]
    exact Nat.mod_eq_zero_of_dvd w

/-- More than the entire allowance, even if an old trajectory may start at
any natural up to twice the size of the old target range at level k. -/
theorem excess (T k : Nat) (p : 2 ≤ T) (l : 6*T+4 ≤ k) :
    ∃ start, ∀ j ≤ Distribution.budget k, let i := start+6^T*j
      3*2^k ≤ i ∧ i < 4*2^k ∧ i%4 ≠ 2 ∧
        ∀ y t s, y ≤ 6*2^k → t ≤ T → s ≤ T → run (3*i+2) t ≠ run y s := by
  have space : 6^T*(Distribution.budget k+2) ≤ 2^k := by
    have a : 6^T ≤ 2^(3*T) := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    have b : Distribution.budget k+2 ≤ 2^(k/2+2) := by
      unfold Distribution.budget
      rw [Nat.pow_add]
      have : 0 < 2^(k/2) := Nat.pow_pos (by decide)
      omega
    apply Nat.le_trans (Nat.mul_le_mul a b)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨r,u,h⟩ := seed T
  let q := 3*2^k/6^T
  have e : 6^T*q + (3*2^k)%6^T = 3*2^k := Nat.div_add_mod _ _
  have f := Nat.mod_lt (3*2^k) (Nat.pow_pos (by decide) : 0<6^T)
  refine ⟨r+6^T*(q+1),?_⟩
  intro j hj
  dsimp only
  rw [Nat.add_assoc,← Nat.mul_add]
  obtain ⟨a,b⟩ := h (q+1+j)
  have low : 3*2^k ≤ r+6^T*(q+1+j) := by
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega
  refine ⟨low,?_,?_,isolated low a b⟩
  · have g := Nat.le_trans (Nat.mul_le_mul_left (6^T) (Nat.add_le_add_right hj 2)) space
    rw [Nat.mul_add,Nat.mul_two] at g
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
    omega
  · have : 4 ∣ r+6^T*(q+1+j)+1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 p) a
    omega

end Collatz.Fence
