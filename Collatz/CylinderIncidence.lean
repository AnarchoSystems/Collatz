import Collatz.Moving

/-! Synchronized divisibility along an entire parity cylinder. -/
namespace Collatz.CylinderIncidence

/-- An observation records the time and the divisor tested there. -/
abbrev Test := Nat × Nat

def Hits (x : Nat) (tests : List Test) : Prop :=
  ∀ t ∈ tests, t.2 ∣ run x t.1

def period : List Test → Nat
  | [] => 1
  | t :: ts => Nat.lcm t.2 (period ts)

theorem period_dvd (ts : List Test) (j : Nat) :
    period ts ∣ j ↔ ∀ t ∈ ts, t.2 ∣ j := by
  induction ts with
  | nil => simp [period]
  | cons a ts ih =>
    simp only [period, List.forall_mem_cons, ← ih]
    exact ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_lcm_left _ _) h,
      Nat.dvd_trans (Nat.dvd_lcm_right _ _) h⟩, fun h => Nat.lcm_dvd h.1 h.2⟩

/-- A common divisor test at any cut detects precisely the free index
modulo its divisor, even if the cut is strictly inside the cylinder. -/
theorem cut {x k i d : Nat} (hi : i ≤ k) (c : Nat.Coprime d 6)
    (h : d ∣ run x i) (j : Nat) :
    d ∣ run (x + 2^k*j) i ↔ d ∣ j := by
  have a : Nat.Coprime d 2 := Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) c
  have b : Nat.Coprime d 3 := Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) c
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.pow_add, Nat.mul_assoc, affine, Nat.dvd_add_right h]
  exact ⟨fun u => (a.pow_right s).dvd_of_dvd_mul_left
    ((b.pow_right _).dvd_of_dvd_mul_left u),
    fun u => Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd u _) _⟩

/-- Once one simultaneous realization exists, all later realizations
in this cylinder are an exact progression. No independence assumption. -/
theorem synchronized {x k : Nat} {ts : List Test}
    (valid : ∀ t ∈ ts, t.1 ≤ k ∧ Nat.Coprime t.2 6)
    (h : Hits x ts) (j : Nat) :
    Hits (x + 2^k*j) ts ↔ period ts ∣ j := by
  rw [period_dvd]
  have e := fun t ht => cut (valid t ht).1 (valid t ht).2 (h t ht) j
  exact ⟨fun g t ht => (e t ht).mp (g t ht), fun g t ht => (e t ht).mpr (g t ht)⟩

/-- Least common multiple of the positive indices through n. -/
def spanLCM : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (n+1) (spanLCM n)

theorem span_dvd {j n : Nat} (hj : 0 < j) (hn : j ≤ n) : j ∣ spanLCM n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [spanLCM]
    by_cases h : j = n+1
    · rw [h]; exact Nat.dvd_lcm_left _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_lcm_right _ _)

/-- Each test may be witnessed by a different pair and at a different cut. -/
theorem overlap {ts : List Test} {k n : Nat}
    (pairs : ∀ t ∈ ts, t.1 ≤ k ∧ Nat.Coprime t.2 6 ∧
      ∃ x j, 0 < j ∧ j ≤ n ∧ t.2 ∣ run x t.1 ∧ t.2 ∣ run (x + 2^k*j) t.1) :
    period ts ∣ spanLCM n := by
  apply (period_dvd _ _).mpr
  intro t ht
  obtain ⟨hi,c,x,j,hj,hn,h,g⟩ := pairs t ht
  exact Nat.dvd_trans ((cut hi c h j).mp g) (span_dvd hj hn)

private theorem scaled (x i : Nat) :
    2^i * run x i = Moving.slope x i * x + Moving.offset 0 x i := by
  simpa [Moving.value, run] using Moving.affine 0 x i

/-- A later cut on a larger copy. The correction belongs to the lower
copy alone. The certificate is independent of the absolute starting
height once the word and index gap are specified. -/
theorem staggered {x i t s j d : Nat} (c : Nat.Coprime d 2)
    (h : d ∣ run x i) :
    d ∣ run (x + 2^(i+t+s)*j) (i+t) ↔
    d ∣ Moving.offset 0 (run x i) t +
      2^t * (3^odds x (i+t) * (2^s*j)) := by
  rw [Nat.pow_add 2 (i+t), Nat.mul_assoc, affine]
  have e : d ∣ Moving.slope (run x i) t * run x i := Nat.dvd_mul_left_of_dvd h _
  have f : ∀ a, d ∣ a ↔ d ∣ 2^t * a :=
    fun _ => ⟨fun u => Nat.dvd_mul_left_of_dvd u _, (c.pow_right t).dvd_of_dvd_mul_left⟩
  rw [f, Nat.mul_add, run_add x i t, scaled, Nat.add_assoc, Nat.dvd_add_right e]

/-- In the reverse direction cancellation would invalidate a size
bound. The next lemmas exclude it for positive index gaps. -/
theorem reverse_staggered {x i t s j d : Nat} (c : Nat.Coprime d 2)
    (h : d ∣ run (x + 2^(i+t+s)*j) i) :
    d ∣ run x (i+t) ↔
    (Moving.slope (run x i) t * (3^odds x i * (2^(t+s)*j))) % d =
      Moving.offset 0 (run x i) t % d := by
  rw [Nat.add_assoc i, Nat.pow_add, Nat.mul_assoc, affine] at h
  have g := Nat.dvd_mul_left_of_dvd h (Moving.slope (run x i) t)
  rw [Nat.mul_add] at g
  have f : ∀ a, d ∣ a ↔ d ∣ 2^t * a :=
    fun _ => ⟨fun u => Nat.dvd_mul_left_of_dvd u _, (c.pow_right t).dvd_of_dvd_mul_left⟩
  rw [f, run_add, scaled]
  generalize Moving.slope (run x i) t * run x i = a at *
  generalize Moving.slope (run x i) t * (3^odds x i * (2^(t+s)*j)) = b at *
  generalize Moving.offset 0 (run x i) t = z
  constructor
  · intro hz
    have eq : (a+b+z) % d = (a+z+b) % d := by congr 1; omega
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd g, Nat.zero_add, Nat.mod_mod,
      Nat.add_mod, Nat.mod_eq_zero_of_dvd hz, Nat.zero_add, Nat.mod_mod] at eq
    exact eq.symm
  · intro eq
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ← eq, ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd g

theorem offset_ratio (x t : Nat) :
    3 * Moving.offset 0 x t + Moving.slope x t ≤ 2^t * Moving.slope x t := by
  induction t with
  | zero => simp [Moving.offset]
  | succ t ih =>
    rw [Moving.offset, Moving.slope_succ, Nat.pow_succ]
    have hs : 1 ≤ Moving.slope x t := Nat.pow_pos (by decide : 0 < 3)
    have h := Nat.mul_le_mul_left (2^t) hs
    rw [Nat.mul_one] at h
    unfold Moving.kick
    split
    · rename_i e
      rw [e, Nat.pow_zero, Nat.one_mul, Nat.one_mul, Nat.mul_zero, Nat.add_zero,
        Nat.mul_right_comm]
      omega
    · rename_i e
      rw [show run x t % 2 = 1 by omega, Nat.pow_one, Nat.mul_one,
        Nat.mul_assoc (2^t), ← Nat.mul_assoc 2, Nat.mul_left_comm (2^t)]
      omega

theorem reverse_bound {x i t s j d : Nat} (c : Nat.Coprime d 2) (hj : 0 < j)
    (h : d ∣ run (x + 2^(i+t+s)*j) i) (g : d ∣ run x (i+t)) :
    d + Moving.offset 0 (run x i) t ≤
      Moving.slope (run x i) t * (3^odds x i * (2^(t+s)*j)) := by
  have e := (reverse_staggered c h).mp g
  have hs : 0 < Moving.slope (run x i) t := Nat.pow_pos (by decide : 0 < 3)
  have a := offset_ratio (run x i) t
  have b : 2^t ≤ 3^odds x i * (2^(t+s)*j) := by
    rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.mul_pos (Nat.pow_pos (by decide)) hj))
  have u := Nat.mul_le_mul_left (Moving.slope (run x i) t) b
  rw [Nat.mul_comm _ (2^t)] at u
  generalize Moving.slope (run x i) t * (3^odds x i * (2^(t+s)*j)) = B at *
  generalize Moving.offset 0 (run x i) t = C at *
  have l : C < B := by omega
  have hd : d ∣ B - C := by
    have q := Nat.mod_add_div B d
    have r := Nat.mod_add_div C d
    rw [e] at q
    refine ⟨B/d - C/d, ?_⟩
    rw [Nat.mul_sub]
    omega
  have := Nat.le_of_dvd (by omega : 0 < B-C) hd
  omega

end Collatz.CylinderIncidence
