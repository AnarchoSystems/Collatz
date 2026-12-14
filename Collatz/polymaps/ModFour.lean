/-!
# Transfer stages on two exponents

A stage starts at `(2*n, 0)`. The first leg moves units from the first
exponent to the second. A turn changes the parity of the first exponent.
The return leg consumes the second exponent, and an endpoint update
returns the first exponent to an even value.
-/

namespace Collatz.Polymaps.ModFour

/-- The exponent-pair update with return coefficient `2*d` and an endpoint update. -/
def step (d : Nat) (endpoint : Nat → Nat) (s : Nat × Nat) : Nat × Nat :=
  if s.1 % 2 = 0 then
    if 2 ≤ s.1 then (s.1 - 2, s.2 + 1)
    else if 0 < s.2 then (s.1 + 1, s.2)
    else s
  else if 0 < s.2 then (s.1 + 2 * d, s.2 - 1)
  else if 3 ≤ s.1 then (endpoint s.1, 0)
  else s

def stageLength (n : Nat) : Nat := 2 * n + 2

private theorem repeat_succ {α : Type u} (f : α → α) (n : Nat) (s : α) :
    Nat.repeat f (n + 1) s = f (Nat.repeat f n s) := rfl

private theorem repeat_add {α : Type u} (f : α → α) (a b : Nat) (s : α) :
    Nat.repeat f (a + b) s = Nat.repeat f b (Nat.repeat f a s) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, repeat_succ, repeat_succ, ih]

theorem outbound_leg (d : Nat) (endpoint : Nat → Nat) (n k : Nat) (hk : k ≤ n) :
    Nat.repeat (step d endpoint) k (2 * n, 0) = (2 * (n - k), k) := by
  induction k with
  | zero => simp [Nat.repeat]
  | succ k ih =>
    rw [repeat_succ, ih (by omega), step]
    simp only [ite_eq_left (show 2 * (n - k) % 2 = 0 by omega),
      ite_eq_left (show 2 ≤ 2 * (n - k) by omega)]
    congr 1
    omega

theorem turn_step (d : Nat) (endpoint : Nat → Nat) {n : Nat} (hn : 0 < n) :
    step d endpoint (0, n) = (1, n) := by
  simp [step, hn]

theorem return_leg (d : Nat) (endpoint : Nat → Nat) (n k : Nat) (hk : k ≤ n) :
    Nat.repeat (step d endpoint) k (1, n) = (2 * (d * k) + 1, n - k) := by
  induction k with
  | zero => simp [Nat.repeat]
  | succ k ih =>
    rw [repeat_succ, ih (by omega), step]
    simp only [ite_eq_right (show (2 * (d * k) + 1) % 2 ≠ 0 by omega),
      ite_eq_left (show 0 < n - k by omega), Nat.mul_succ d k]
    congr 1 <;> omega

private theorem stage_return_part (d : Nat) (endpoint : Nat → Nat) {n k : Nat}
    (hn : 0 < n) (hk : k ≤ n) :
    Nat.repeat (step d endpoint) (n + 1 + k) (2 * n, 0) = (2 * (d * k) + 1, n - k) := by
  rw [repeat_add, repeat_succ,
    outbound_leg _ _ _ _ (Nat.le_refl n), Nat.sub_self, Nat.mul_zero,
    turn_step d endpoint hn, return_leg _ _ _ _ hk]

theorem stage_before_endpoint (d : Nat) (endpoint : Nat → Nat) {n : Nat} (hn : 0 < n) :
    Nat.repeat (step d endpoint) (2 * n + 1) (2 * n, 0) = (2 * (d * n) + 1, 0) := by
  rw [show 2 * n + 1 = n + 1 + n by omega,
    stage_return_part d endpoint hn (Nat.le_refl n), Nat.sub_self]

/-- Between the stage boundaries the pair has positive second exponent or odd first exponent. -/
theorem stage_interior (d : Nat) (endpoint : Nat → Nat) {n t : Nat}
    (hn : 0 < n) (ht : 0 < t) (hstage : t < stageLength n) :
    let s := Nat.repeat (step d endpoint) t (2 * n, 0)
    s.1 % 2 ≠ 0 ∨ s.2 ≠ 0 := by
  dsimp
  by_cases h : t ≤ n
  · rw [outbound_leg d endpoint n t h]
    exact Or.inr (by omega)
  · have hk : t - (n + 1) ≤ n := by unfold stageLength at hstage; omega
    rw [show t = n + 1 + (t - (n + 1)) by omega, stage_return_part d endpoint hn hk]
    exact Or.inl (by omega)

theorem stage (d : Nat) (endpoint : Nat → Nat) {n : Nat} (hd : 0 < d) (hn : 0 < n) :
    Nat.repeat (step d endpoint) (stageLength n) (2 * n, 0) = (endpoint (2 * (d * n) + 1), 0) := by
  have hdn := Nat.mul_pos hd hn
  rw [stageLength, show 2 * n + 2 = (2 * n + 1) + 1 by omega, repeat_succ,
    stage_before_endpoint d endpoint hn, step]
  simp [show 3 ≤ 2 * (d * n) + 1 by omega]

theorem stage_sub_one {d n : Nat} (hd : 0 < d) (hn : 0 < n) :
    Nat.repeat (step d (· - 1)) (stageLength n) (2 * n, 0) = (2 * (d * n), 0) := by
  rw [stage d _ hd hn, Nat.add_sub_cancel]

theorem stage_sub_three {d n : Nat} (hd : 0 < d) (hn : 0 < n) :
    Nat.repeat (step d (· - 3)) (stageLength n) (2 * n, 0) = (2 * (d * n - 1), 0) := by
  rw [stage d _ hd hn]
  congr 1
  omega

theorem stage_add_one {d n : Nat} (hd : 0 < d) (hn : 0 < n) :
    Nat.repeat (step d (· + 1)) (stageLength n) (2 * n, 0) = (2 * (d * n + 1), 0) := by
  rw [stage d _ hd hn, Nat.mul_succ]

/-- Total length of stages with parameters from 1 through `n`. -/
def consecutiveTime : Nat → Nat
  | 0 => 0
  | n + 1 => consecutiveTime n + stageLength (n + 1)

theorem consecutive_time (n : Nat) : consecutiveTime n = n ^ 2 + 3 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [consecutiveTime, ih, stageLength]
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

theorem drain_orbit (n : Nat) :
    Nat.repeat (step 1 (· - 3)) (n ^ 2 + 3 * n) (2 * n, 0) = (0, 0) := by
  rw [← consecutive_time]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [consecutiveTime, Nat.add_comm, repeat_add, stage_sub_three (by decide) (by omega)]
    simpa using ih

private theorem growth_orbit_from_one (k : Nat) :
    Nat.repeat (step 1 (· + 1)) (consecutiveTime k) (2, 0) = (2 * (k + 1), 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [consecutiveTime, repeat_add, ih, stage_add_one (by decide) (by omega), Nat.one_mul]

theorem growth_time {m : Nat} (hm : 0 < m) :
    consecutiveTime (m - 1) = m ^ 2 + m - 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
  rw [Nat.add_comm 1 k, Nat.add_sub_cancel, consecutive_time]
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

theorem growth_orbit {m : Nat} (hm : 0 < m) :
    Nat.repeat (step 1 (· + 1)) (m ^ 2 + m - 2) (2, 0) = (2 * m, 0) := by
  rw [← growth_time hm, growth_orbit_from_one, Nat.sub_add_cancel (by omega : 1 ≤ m)]

/-- Total length before the stage with parameter `2^k` in the doubling orbit. -/
def doublingTime : Nat → Nat
  | 0 => 0
  | k + 1 => doublingTime k + stageLength (2 ^ k)

theorem doubling_time (k : Nat) : doublingTime k = 2 * (2 ^ k - 1) + 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [doublingTime, ih, stageLength, Nat.pow_succ]
    have := Nat.two_pow_pos k
    omega

theorem doubling_orbit (k : Nat) :
    Nat.repeat (step 2 (· - 1)) (2 * (2 ^ k - 1) + 2 * k) (2, 0) = (2 * 2 ^ k, 0) := by
  rw [← doubling_time]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [doublingTime, repeat_add, ih, stage_sub_one (by decide) (Nat.two_pow_pos k), Nat.pow_succ,
      Nat.mul_comm 2 (2 ^ k)]

theorem code_mod_four (i j : Nat) :
    (3 ^ i * 5 ^ j) % 4 = if i % 2 = 0 then 1 else 3 := by
  have h5 : 5 ^ j % 4 = 1 := by
    rw [Nat.pow_mod, show 5 % 4 = 1 by decide, Nat.one_pow]
  rw [Nat.mul_mod, h5, Nat.mul_one, Nat.mod_mod]
  induction i with
  | zero => decide
  | succ i ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]
    by_cases h : i % 2 = 0
    · simp [h, show (i + 1) % 2 ≠ 0 by omega]
    · simp [h, show (i + 1) % 2 = 0 by omega]

end Collatz.Polymaps.ModFour
