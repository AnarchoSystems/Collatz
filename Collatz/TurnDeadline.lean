import Collatz.TurnHits

/-! Deadlines for new divisibility events using only the initial height. -/
namespace Collatz.TurnHits

variable {x t : Nat}

theorem bit_rate (high : ∀ i < t, 32 ≤ run x i) (pos : 0 < x) :
    5*t + 5*(run x t).log2 ≤ 8*odds x t + 5*(x.log2+1) := by
  have a := SmallHits.power_rate high
  have b := Nat.pow_le_pow_left (Nat.log2_self_le (Nat.ne_of_gt (run_pos x t pos))) 5
  have c := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=x))) 5
  have d := Nat.le_trans (Nat.mul_le_mul_left _ b) (Nat.le_trans a (Nat.mul_le_mul_left _ c))
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add] at d
  rw [Nat.mul_comm (Nat.log2 _), Nat.mul_comm (x.log2+1)] at d
  exact Nat.le_of_not_gt fun l => Nat.not_lt_of_ge d (Nat.pow_lt_pow_right (by decide) l)

theorem streak_size (h : 0 < streak x t) :
    60 + 19*streak x t ≤ 12*(run x t).log2 := by
  have a := Nat.le_of_dvd (Nat.succ_pos _) (power x t h)
  have b := Nat.lt_log2_self (n:=run x t)
  have c : 2^6*3^(streak x t) ≤ 2^((run x t).log2+1) := by omega
  have d := Nat.pow_le_pow_left c 12
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (streak _ _),
    Nat.pow_mul 3, ← Nat.pow_mul 2] at d
  have f := Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (by decide : 2^19 ≤ 3^12) (streak x t))) d
  rw [← Nat.pow_mul, ← Nat.pow_add] at f
  have u : 6*12 + 19*streak x t ≤ ((run x t).log2+1)*12 :=
    Nat.le_of_not_gt fun l => Nat.not_lt_of_ge f (Nat.pow_lt_pow_right (by decide) l)
  omega

def allowance (x t : Nat) := 5*x.log2 + 74 + 40*count x t + 4*paid x t

theorem expenses (high : ∀ i < t, 32 ≤ run x i) (pos : 0 < x) :
    t + 2*(run x t).log2 + 25 ≤ allowance x t ∧
    240 + 24*streak x t ≤ 5*allowance x t := by
  have a := bit_rate high pos
  have b := budget x t
  have c : score x < 12 := Nat.mod_lt _ (by decide)
  have d : streak x t ≤ t := by
    clear a b high
    induction t with
    | zero => simp [streak]
    | succ t ih => rw [streak]; split <;> omega
  unfold allowance
  by_cases z : 0 < streak x t
  · have := streak_size z
    constructor <;> omega
  constructor <;> omega

theorem funding (high : ∀ i < t, 32 ≤ run x i) (pos : 0 < x) :
    6^(count x t)*allowance x t ≤ 11^(count x t)*(5*x.log2+74) := by
  induction t with
  | zero => simp [allowance,count,paid]
  | succ t ih =>
    have u : ∀ i < t, 32 ≤ run x i := fun i h => high i (by omega)
    have a := ih u
    have b := (expenses u pos).2
    have h : hit (run x t) = 0 ∨ hit (run x t) = 1 := by unfold hit; split <;> simp
    rcases h with z|z
    · simpa [allowance,count,paid,z] using a
    have k : 6*allowance x (t+1) ≤ 11*allowance x t := by
      unfold allowance at *
      rw [count,paid,z]
      split <;> omega
    rw [count,z,Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm (11^_), Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ k) (by
      rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left 11 a)

theorem deadline (high : ∀ i < t, 32 ≤ run x i) (pos : 0 < x) :
    6^(count x t)*(t + 2*(run x t).log2 + 25) ≤ 11^(count x t)*(5*x.log2+74) :=
  Nat.le_trans (Nat.mul_le_mul_left _ (expenses high pos).1) (funding high pos)

theorem escape_deadline (esc : Escapes x) (t : Nat) :
    6^(count x t)*(t + 2*(run x t).log2 + 25) ≤ 11^(count x t)*(5*x.log2+74) := by
  refine deadline ?_ (Nat.lt_of_lt_of_le (by decide : 0<8) (esc.high 0))
  intro i _
  have p := esc.high i
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨j,e⟩ := hits _ (descentOK_sound _ _ small_65536 _ (by omega : 0 < run x i) (by omega))
  apply esc.tail i j (j+2) (by omega)
  rw [run_add,e]
  rfl

end Collatz.TurnHits
