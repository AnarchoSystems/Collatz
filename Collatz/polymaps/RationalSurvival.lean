/-!
# A rational transfer on two exponents

A round trip starts at `(2*(D*k+r), 0)`. The outbound leg transfers
`k` units into the second exponent. After a turn the return leg brings
the second exponent back to zero. A final division by 3 yields the
pair `(2*(E*k+c), 0)`.
-/

namespace Collatz.Polymaps.RationalSurvival

def code (s : Nat × Nat) : Nat := 3 ^ s.1 * 5 ^ s.2

def outboundStep (D : Nat) (s : Nat × Nat) : Nat × Nat :=
  (s.1 - 2 * D, s.2 + 1)

def turnStep (r c : Nat) (s : Nat × Nat) : Nat × Nat :=
  (s.1 + (1 + 2 * c - 2 * r), s.2)

def inboundStep (E : Nat) (s : Nat × Nat) : Nat × Nat :=
  (s.1 + 2 * E, s.2 - 1)

def finishStep (s : Nat × Nat) : Nat × Nat := (s.1 - 1, s.2)

theorem code_even_axis (n : Nat) : code (2 * n, 0) = 9 ^ n := by
  simp [code, Nat.pow_mul]

theorem outbound_mul_div (D i j : Nat) :
    5 * code (i + 2 * D, j) / 3 ^ (2 * D) = code (outboundStep D (i + 2 * D, j)) := by
  have h : 5 * code (i + 2 * D, j) = 3 ^ (2 * D) * code (i, j + 1) := by
    change 5 * (3 ^ (i + 2 * D) * 5 ^ j) = 3 ^ (2 * D) * (3 ^ i * 5 ^ (j + 1))
    rw [Nat.pow_add 3, Nat.pow_succ 5]
    ac_rfl
  rw [h, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  simp [outboundStep]

theorem turn_mul (r c i j : Nat) :
    3 ^ (1 + 2 * c - 2 * r) * code (i, j) = code (turnStep r c (i, j)) := by
  change 3 ^ (1 + 2 * c - 2 * r) * (3 ^ i * 5 ^ j) =
    3 ^ (i + (1 + 2 * c - 2 * r)) * 5 ^ j
  rw [Nat.pow_add]
  ac_rfl

theorem inbound_mul_div (E i j : Nat) :
    3 ^ (2 * E) * code (i, j + 1) / 5 = code (inboundStep E (i, j + 1)) := by
  have h : 3 ^ (2 * E) * code (i, j + 1) = 5 * code (i + 2 * E, j) := by
    change 3 ^ (2 * E) * (3 ^ i * 5 ^ (j + 1)) = 5 * (3 ^ (i + 2 * E) * 5 ^ j)
    rw [Nat.pow_add 3, Nat.pow_succ 5]
    ac_rfl
  rw [h, Nat.mul_div_cancel_left _ (by decide)]
  simp [inboundStep]

theorem finish_div_three (i j : Nat) :
    code (i + 1, j) / 3 = code (finishStep (i + 1, j)) := by
  change 3 ^ (i + 1) * 5 ^ j / 3 = 3 ^ (i + 1 - 1) * 5 ^ j
  rw [Nat.pow_succ, Nat.mul_comm (3 ^ i) 3, Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (by decide), Nat.add_sub_cancel]

private theorem repeat_succ {α : Type u} (f : α → α) (n : Nat) (s : α) :
    Nat.repeat f (n + 1) s = f (Nat.repeat f n s) := rfl

theorem outbound_leg (D k r t : Nat) (ht : t ≤ k) :
    Nat.repeat (outboundStep D) t (2 * (D * k + r), 0) = (2 * (D * (k - t) + r), t) := by
  induction t with
  | zero => simp [Nat.repeat]
  | succ t ih =>
    rw [repeat_succ, ih (by omega), outboundStep]
    rw [show k - t = k - (t + 1) + 1 by omega, Nat.mul_succ D]
    congr 1
    omega

theorem turn_exponent {r c : Nat} (hc : r < c) (k : Nat) :
    turnStep r c (2 * r, k) = (1 + 2 * c, k) := by
  unfold turnStep
  congr 1
  omega

theorem inbound_leg (E c k t : Nat) (ht : t ≤ k) :
    Nat.repeat (inboundStep E) t (1 + 2 * c, k) = (1 + 2 * (E * t + c), k - t) := by
  induction t with
  | zero => simp [Nat.repeat]
  | succ t ih =>
    rw [repeat_succ, ih (by omega), inboundStep, Nat.mul_succ E]
    congr 1 <;> omega

def roundTrip (D E k r c : Nat) (s : Nat × Nat) : Nat × Nat :=
  finishStep (Nat.repeat (inboundStep E) k
    (turnStep r c (Nat.repeat (outboundStep D) k s)))

theorem round_trip (D E k : Nat) {r c : Nat} (hc : r < c) :
    roundTrip D E k r c (2 * (D * k + r), 0) = (2 * (E * k + c), 0) := by
  rw [roundTrip, outbound_leg _ _ _ _ (Nat.le_refl k), Nat.sub_self, Nat.mul_zero,
    Nat.zero_add, turn_exponent hc, inbound_leg _ _ _ _ (Nat.le_refl k), Nat.sub_self]
  simp [finishStep, Nat.add_comm 1]

theorem round_trip_code (D E k : Nat) {r c : Nat} (hc : r < c) :
    code (roundTrip D E k r c (2 * (D * k + r), 0)) = 9 ^ (E * k + c) := by
  rw [round_trip D E k hc, code_even_axis]

theorem round_trip_growth {D E r c : Nat} (hE : D < E) (hc : r < c) (k : Nat) :
    code (2 * (D * k + r), 0) < code (roundTrip D E k r c (2 * (D * k + r), 0)) := by
  rw [code_even_axis, round_trip_code D E k hc]
  have hmul := Nat.mul_le_mul_right k (Nat.le_of_lt hE)
  exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- Exact scaling by `A/B > 1` advances a positive integer by at least one. -/
theorem exact_scale_grows {A B Z P : Nat} (hA : B < A) (hZ : 0 < Z)
    (hscale : B * P = A * Z) : Z + 1 ≤ P := by
  have hmul := Nat.mul_lt_mul_of_pos_right hA hZ
  rw [← hscale] at hmul
  exact Nat.lt_of_not_ge fun h => Nat.not_lt_of_ge (Nat.mul_le_mul_left B h) hmul

theorem return_coefficient_gt {A B D : Nat} (hA : B < A) (hD : 0 < D)
    (hdiv : B ∣ A * D) : D < A * D / B :=
  exact_scale_grows hA hD (Nat.mul_div_cancel' hdiv)

def packedHeight (K h s : Nat) : Nat := K * h + s

theorem packed_control {K h s : Nat} (hs : s < K) : packedHeight K h s % K = s := by
  unfold packedHeight
  rw [Nat.add_comm, Nat.mul_comm K, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]

theorem packed_advance (K h s P : Nat) :
    packedHeight K (h + P) s = packedHeight K h s + K * P := by
  unfold packedHeight
  rw [Nat.mul_add, Nat.add_right_comm]

/-- Strict height growth dominates any change of the bounded input control. -/
theorem packed_height_lt {K h h' s s' : Nat} (hs : s < K) (hh : h < h') :
    packedHeight K h s < packedHeight K h' s' := by
  have hmul := Nat.mul_le_mul_left K (show h + 1 ≤ h' by omega)
  rw [Nat.mul_succ] at hmul
  unfold packedHeight
  omega

end Collatz.Polymaps.RationalSurvival
