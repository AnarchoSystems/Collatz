import Collatz.PrimeAssignment
import Collatz.SmallHits

/-! Two probes retaining the small-prime tests with primitive, distinct rows. -/
namespace Collatz.PrimitiveProbes

def shift (x : Nat) (b : Bool) :=
  if b then 1 + 385*((6-x%6)%6) else 385*((7-x%6)%6)

def probe (x : Nat) (b : Bool) := x + shift x b

theorem residue (x : Nat) (b : Bool) :
    probe x b % 6 = 1 ∧ probe x b % 385 = (x+b.toNat)%385 ∧ shift x b ≤ 1926 := by
  cases b <;> simp only [probe,shift,Bool.toNat_true,Bool.toNat_false,
    Bool.false_eq_true, ↓reduceIte] <;> omega

def coeff (x i : Nat) (b : Bool) :=
  Moving.offset 0 x i + 2^i*shift (run x i) b

theorem evaluate (x i : Nat) (b : Bool) :
    Moving.slope x i * x + coeff x i b = 2^i * probe (run x i) b := by
  have v : 2^i * run x i = Moving.slope x i * x + Moving.offset 0 x i := by
    simpa [Moving.value, run] using Moving.affine 0 x i
  rw [coeff, ← Nat.add_assoc, ← v, probe, Nat.mul_add]

theorem primitive (x i : Nat) (b : Bool) :
    Nat.Coprime (Moving.slope x i) (coeff x i b) := by
  have u := (residue (run x i) b).1
  have a : Nat.Coprime 3 (2^i * probe (run x i) b) :=
    ((by decide : Nat.Coprime 3 2).pow_right _).mul_right
      (Progressions.unit3 (by omega)).symm
  have h : Nat.Coprime (Moving.slope x i) (2^i * probe (run x i) b) := a.pow_left _
  rw [← evaluate, Nat.coprime_iff_gcd_eq_one, Nat.gcd_mul_left_add_right] at h
  exact h

theorem distinct (x i j : Nat) (b c : Bool) (ne : i ≠ j ∨ b ≠ c) :
    Moving.slope x i * coeff x j c ≠ Moving.slope x j * coeff x i b := by
  intro eq
  have h : Moving.slope x i * (2^j*probe (run x j) c) =
      Moving.slope x j * (2^i*probe (run x i) b) := by
    rw [← evaluate, ← evaluate, Nat.mul_add, Nat.mul_add (Moving.slope x j),
      Nat.mul_left_comm, eq]
  have aux {r s : Nat} {u v : Bool} (l : r < s)
      (e : Moving.slope x r * (2^s*probe (run x s) v) =
        Moving.slope x s * (2^r*probe (run x r) u)) : False := by
    have d := Nat.pow_dvd_pow 2 l
    have f := Nat.dvd_mul_left_of_dvd
      (Nat.dvd_mul_right_of_dvd d (probe (run x s) v)) (Moving.slope x r)
    rw [e, Nat.mul_left_comm, Nat.pow_succ] at f
    have a := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos r) f
    have z := (residue (run x r) u).1
    have t : Nat.Coprime (Moving.slope x s * probe (run x r) u) 2 :=
      (Progressions.unit2 (odd_pow _)).mul_left (Progressions.unit2 (by omega))
    have := t.symm.eq_one_of_dvd a
    omega
  by_cases e : i = j
  · subst j
    have same := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)
      (n := odds x i)) h
    have g := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i) same
    have a := (residue (run x i) b).2.1
    have d := (residue (run x i) c).2.1
    rw [← g] at a
    cases b <;> cases c <;> simp at ne a d <;> omega
  rcases Nat.lt_or_gt_of_ne e with l|l
  · exact aux l h
  exact aux l h.symm

def value (x i : Nat) (b : Bool) := Moving.slope x i * x + coeff x i b

def total (x : Nat) : Nat → Nat
  | 0 => 1
  | t+1 => total x t * (value x t false * value x t true)

def cover (x : Nat) : Nat → Nat
  | 0 => 1
  | t+1 => Nat.lcm (cover x t) (Nat.lcm (value x t false) (value x t true))

private theorem factor (x : Nat) :
    ∃ a b, probe x false * probe x true = a*b ∧ a ∣ 385 ∧ 5^SmallHits.hit x ≤ a := by
  have l : probe x false % 385 = x % 385 := (residue x false).2.1
  have r : probe x true % 385 = (x+1) % 385 := (residue x true).2.1
  have aux (p : Nat) (u : p ∣ 385) (v : 5 ≤ p) (h : p ∣ x ∨ p ∣ x+1) :
      ∃ a b, probe x false * probe x true = a*b ∧ a ∣ 385 ∧ 5^1 ≤ a := by
    have d : p ∣ probe x false * probe x true := by
      rcases h with h|h
      · apply Nat.dvd_mul_right_of_dvd
        rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd _ u, l, Nat.mod_mod_of_dvd _ u]
        exact Nat.mod_eq_zero_of_dvd h
      apply Nat.dvd_mul_left_of_dvd
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd _ u, r, Nat.mod_mod_of_dvd _ u]
      exact Nat.mod_eq_zero_of_dvd h
    obtain ⟨b,hb⟩ := d
    exact ⟨p,b,hb,u,by simpa using v⟩
  unfold SmallHits.hit
  split
  · rename_i h
    rcases h with h|h|h|h|h|h
    all_goals first
      | exact aux 5 (by decide) (by decide) (by omega)
      | exact aux 7 (by decide) (by decide) (by omega)
      | exact aux 11 (by decide) (by decide) (by omega)
  exact ⟨1,_,(Nat.one_mul _).symm,Nat.one_dvd _,by decide⟩

private theorem next (x t : Nat) :
    SmallHits.count x (t+1) = SmallHits.count x t + SmallHits.hit (run x t) := by
  induction t generalizing x with
  | zero => simp [SmallHits.count,run]
  | succ t ih =>
    rw [SmallHits.count,ih, SmallHits.count,run, Nat.add_assoc]

theorem extract (x t : Nat) :
    ∃ A B, total x t = 2^(t*(t-1))*A*B ∧ 5^SmallHits.count x t ≤ A ∧
      A ∣ 385^t ∧ cover x t ∣ 2^(t-1)*385*B := by
  induction t with
  | zero => exact ⟨1,1,rfl,Nat.le_refl _,Nat.one_dvd _,Nat.one_dvd _⟩
  | succ t ih =>
    obtain ⟨A,B,h,l,d,c⟩ := ih
    obtain ⟨a,b,e,f,g⟩ := factor (run x t)
    refine ⟨A*a,B*b,?_,?_,?_,?_⟩
    · rw [total,h,Nat.add_sub_cancel,show (t+1)*t = t*(t-1)+t+t by
        cases t <;> simp <;> grind, Nat.pow_add,Nat.pow_add]
      unfold value
      rw [evaluate,evaluate, Nat.mul_mul_mul_comm (2^t) _ (2^t),e]
      ac_rfl
    · rw [next,Nat.pow_add]
      exact Nat.mul_le_mul l g
    · rw [Nat.pow_succ]
      exact Nat.mul_dvd_mul d f
    rw [cover,Nat.add_sub_cancel]
    apply Nat.lcm_dvd
    · exact Nat.dvd_trans c (Nat.mul_dvd_mul
        (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow _ (by omega)) _) (Nat.dvd_mul_right ..))
    unfold value
    rw [evaluate,evaluate,Nat.lcm_mul_left, Nat.mul_assoc (2^t)]
    apply Nat.mul_dvd_mul_left
    apply Nat.dvd_trans (Nat.lcm_dvd_mul ..)
    rw [e]
    exact Nat.mul_dvd_mul f (Nat.dvd_mul_left ..)

theorem loss (x t : Nat) :
    2^((t-1)^2) * 5^SmallHits.count x t * cover x t ≤ 385 * total x t := by
  obtain ⟨A,B,h,l,d,c⟩ := extract x t
  have pos : 0 < total x t := by
    clear h l d c
    have v (i : Nat) (b : Bool) : 0 < value x i b := by
      unfold value
      rw [evaluate]
      have := (residue (run x i) b).1
      exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    induction t with
    | zero => exact Nat.zero_lt_one
    | succ t ih => exact Nat.mul_pos ih (Nat.mul_pos (v t _) (v t _))
  rw [h] at pos ⊢
  have pb := Nat.pos_of_mul_pos_left pos
  have m := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (by decide)) pb) c
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ l) m)
  rw [show t*(t-1) = (t-1)^2+(t-1) by cases t <;> simp [Nat.pow_two] <;> grind,
    Nat.pow_add]
  exact Nat.le_of_eq (by ac_rfl)

end Collatz.PrimitiveProbes
