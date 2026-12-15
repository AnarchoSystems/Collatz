import Collatz.Growth

/-! A finite potential forcing recurrent divisors on the two observations x and x+1. -/
namespace Collatz.SmallHits

def hit (x : Nat) : Nat :=
  if x%5 = 0 ∨ x%5 = 4 ∨ x%7 = 0 ∨ x%7 = 6 ∨ x%11 = 0 ∨ x%11 = 10 then 1 else 0

def count (x : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => hit x + count (step x) t

/-- Decimal entry r, starting at the units digit, is the potential at r mod 385. -/
def table : Nat :=
  0121000030002000161000070010000100001530000100160001410002100100000120015400003001200010000037001000011200154000010012000041000390000000112001000000500160001210003500100001120005200003000000018100000001000011000114000050014000163000330010000002001340000000180001400001700100001110014400007001400000100035001000011200150000050014000161000350002000112000040000700100001810003100100001120

def score (x : Nat) := table / 10^(x%385) % 10

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem check : ∀ i : Fin 770,
    2*(i.val%2) + score (step i.val) ≤ 1 + 8*hit i.val + score i.val := by
  decide +kernel

theorem edge (x : Nat) : 2*(x%2) + score (step x) ≤ 1 + 8*hit x + score x := by
  have h := check ⟨x%770, Nat.mod_lt _ (by decide)⟩
  have r : step (x%770) % 385 = step x % 385 := by
    unfold step
    split <;> split <;> omega
  have u : hit (x%770) = hit x := by
    unfold hit
    rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 770), Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 770),
      Nat.mod_mod_of_dvd _ (by decide : 11 ∣ 770)]
  unfold score at *
  dsimp only at h
  rw [r, u, Nat.mod_mod_of_dvd _ (by decide : 385 ∣ 770),
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 770)] at h
  exact h

theorem budget (x t : Nat) :
    2*odds x t + score (run x t) ≤ t + 8*count x t + score x := by
  induction t generalizing x with
  | zero => simp [run, odds, count]
  | succ t ih =>
    rw [odds, count, run]
    have := ih (step x)
    have := edge x
    omega

private theorem local_rate (x : Nat) (hx : 32 ≤ x) :
    2^5 * (step x)^5 ≤ 2^(8*(x%2)) * x^5 := by
  rw [← Nat.mul_pow]
  unfold step
  split
  · rename_i h
    rw [h, show 2*(x/2) = x by omega]
    simp
  rw [show x%2 = 1 by omega, Nat.mul_one]
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (by decide : 0 < 32) (n := 5))
  rw [← Nat.mul_pow, ← Nat.mul_assoc (32^5)]
  apply Nat.le_trans (Nat.pow_le_pow_left (by omega : 32*(2*((3*x+1)/2)) ≤ 97*x) 5)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_right _ (by decide)

theorem power_rate {x t : Nat} (high : ∀ i < t, 32 ≤ run x i) :
    2^(5*t) * (run x t)^5 ≤ 2^(8*odds x t)*x^5 := by
  induction t generalizing x with
  | zero => simp [run, odds]
  | succ t ih =>
    have a := Nat.mul_le_mul_left (2^5) (ih (x := step x) (fun i hi => high (i+1) (by omega)))
    have b := Nat.mul_le_mul_left (2^(8*odds (step x) t)) (local_rate x (high 0 (by omega)))
    rw [run, odds, Nat.mul_succ, Nat.mul_add 8, Nat.pow_add, Nat.pow_add]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at a b ⊢
    exact Nat.le_trans a b

theorem rate {x t : Nat} (high : ∀ i < t, 32 ≤ run x i) (rise : x ≤ run x t)
    (hx : 0 < x) : 5*t ≤ 8*odds x t := by
  have bound := power_rate high
  have h := Nat.le_of_mul_le_mul_right
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rise 5)) bound) (Nat.pow_pos hx)
  exact Nat.le_of_not_gt fun gt => Nat.not_lt_of_ge h (Nat.pow_lt_pow_right (by decide) gt)

theorem cycle {x t : Nat} (big : 2 < x) (ht : 0 < t) (ret : run x t = x) :
    t ≤ 32*count x t := by
  have high (i : Nat) (_ : i < t) : 32 ≤ run x i := by
    apply Nat.le_of_not_gt
    intro low
    have win := descentOK_sound _ _ small_65536 _ (run_pos x i (by omega)) (by omega)
    obtain ⟨a,ha⟩ := hits x (rewind x i win)
    exact Nat.not_lt_of_ge (cycle_trivial x t a ht ret ha) big
  have a := rate high (by omega) (by omega)
  have b := budget x t
  rw [ret] at b
  omega

theorem expanding {x t : Nat} (h : 2^t < 3^odds x t) :
    3*t < 92*count x t + 104 := by
  have v := Nat.pow_lt_pow_left h (by decide : 46 ≠ 0)
  rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm t, Nat.mul_comm (odds x t)] at v
  have w : 29*t < 46*odds x t := by
    apply Nat.lt_of_not_ge
    intro l
    have u := Nat.pow_le_pow_right (by decide : 0 < 3) l
    rw [Nat.pow_mul 3 29] at u
    rw [Nat.pow_mul 2 46] at v
    exact Nat.not_lt_of_ge (Nat.le_trans u (Nat.pow_le_pow_left (by decide) t)) v
  have b := budget x t
  have s : score x < 10 := Nat.mod_lt _ (by decide)
  omega

theorem escape {x : Nat} (esc : Escapes x) :
    ∃ a, ∀ t ≥ a, 3*t < 92*count x t + 104 := by
  obtain ⟨a,h⟩ := multiplier_diverges x esc 1
  exact ⟨a, fun t ht => expanding (by simpa using h t ht)⟩


/-- A real segment closes modulo 385 and attains equality. -/
theorem tight :
    run 280975822 20 % 385 = 280975822 % 385 ∧
    odds 280975822 20 = 14 ∧ count 280975822 20 = 1 := by decide +kernel

def volume (x : Nat) : Nat → Nat
  | 0 => 1
  | t+1 => (x*(x+1))*volume (step x) t

def cover (x : Nat) : Nat → Nat
  | 0 => 1
  | t+1 => Nat.lcm (x*(x+1)) (cover (step x) t)

private theorem local_factor (x : Nat) :
    ∃ a b, x*(x+1) = a*b ∧ a ∣ 385 ∧ 5^hit x ≤ a := by
  have aux (p : Nat) (u : p ∣ 385) (l : 5 ≤ p) (h : p ∣ x ∨ p ∣ x+1) :
      ∃ a b, x*(x+1) = a*b ∧ a ∣ 385 ∧ 5^1 ≤ a := by
    have d : p ∣ x*(x+1) := h.elim (fun v => Nat.dvd_mul_right_of_dvd v _)
      (fun v => Nat.dvd_mul_left_of_dvd v _)
    obtain ⟨b,hb⟩ := d
    exact ⟨p,b,hb,u,by simpa using l⟩
  unfold hit
  split
  · rename_i h
    rcases h with h|h|h|h|h|h
    all_goals first
      | exact aux 5 (by decide) (by decide) (by omega)
      | exact aux 7 (by decide) (by decide) (by omega)
      | exact aux 11 (by decide) (by decide) (by omega)
  exact ⟨1,_,(Nat.one_mul _).symm,Nat.one_dvd _,by decide⟩

/-- The LCM covers the first occurrence of each prime power.
At most one copy of each small prime needs to be removed from the hit product. -/
theorem extract (x t : Nat) :
    ∃ A B, volume x t = A*B ∧ 5^count x t ≤ A ∧ A ∣ 385^t ∧ cover x t ∣ 385*B := by
    induction t generalizing x with
    | zero => exact ⟨1,1,rfl,Nat.le_refl _,Nat.one_dvd _,Nat.one_dvd _⟩
    | succ t ih =>
      obtain ⟨a,b,h,u,l⟩ := local_factor x
      obtain ⟨A,B,H,L,D,U⟩ := ih (step x)
      rw [volume,count,cover,h,H,Nat.pow_add]
      refine ⟨a*A,b*B,by ac_rfl,Nat.mul_le_mul l L,by rw [Nat.pow_succ']; exact Nat.mul_dvd_mul u D,Nat.lcm_dvd ?_ ?_⟩
      · exact Nat.mul_dvd_mul u (Nat.dvd_mul_right ..)
      rw [Nat.mul_left_comm]
      exact Nat.dvd_mul_left_of_dvd U _

theorem loss (x t : Nat) : 5^count x t * cover x t ≤ 385 * volume x t := by
  obtain ⟨A,B,h,l,d,u⟩ := extract x t
  by_cases z : x = 0
  · subst x
    cases t with
    | zero => decide
    | succ t => simp [cover]
  have pos : 0 < volume x t := by
    clear h l d u
    induction t generalizing x with
    | zero => exact Nat.zero_lt_one
    | succ t ih =>
      rw [volume]
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega))
        (ih _ (by unfold step; split <;> omega))
  rw [h] at pos ⊢
  rw [Nat.mul_left_comm 385]
  exact Nat.mul_le_mul l (Nat.le_of_dvd
    (Nat.mul_pos (by decide) (Nat.pos_of_mul_pos_left pos)) u)

theorem smooth (x t : Nat) :
    5^count x t ≤ Nat.gcd (volume x t) (385^t) := by
  obtain ⟨A,B,h,l,d,_⟩ := extract x t
  rw [h]
  exact Nat.le_trans l (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (Nat.pow_pos (by decide)))
    (Nat.dvd_gcd (Nat.dvd_mul_right ..) d))

end Collatz.SmallHits
