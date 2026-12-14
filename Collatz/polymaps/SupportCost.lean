/-!
# Cost bounds along color classes

The minimum of two adjacent bit lengths is controlled by the cost
between the visits. A bound on the increase in length then controls
the destination length by that same cost. Within each color the cost
increments telescope.
-/

namespace Collatz.Polymaps.SupportCost

theorem destination_bound {r d a b : Nat} (hg : b ≤ a + d) (hm : min a b ≤ r * d) :
    b ≤ (r + 1) * d := by
  rw [Nat.add_mul, Nat.one_mul]
  by_cases hab : a ≤ b
  · rw [Nat.min_eq_left hab] at hm
    omega
  · rw [Nat.min_eq_right (by omega : b ≤ a)] at hm
    omega

structure ColorTrace (r W m : Nat) (t n : Nat → Nat) : Prop where
  first_bound : n 0 ≤ W + t 0
  cost_mono : ∀ i, i < m → t i ≤ t (i + 1)
  length_growth : ∀ i, i < m → n (i + 1) ≤ n i + (t (i + 1) - t i)
  min_bound : ∀ i, i < m → min (n i) (n (i + 1)) ≤ r * (t (i + 1) - t i)

/-- Sum a sequence over indices strictly below the second argument. -/
def sumFirst (f : Nat → Nat) (s : Nat) : Nat := ((List.range s).map f).sum

private theorem sum_first_succ (f : Nat → Nat) (s : Nat) :
    sumFirst f (s + 1) = sumFirst f s + f s := by
  simp only [sumFirst, List.range_succ (n := s), List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]

theorem color_bound {r W m : Nat} {t n : Nat → Nat} (trace : ColorTrace r W m t n) :
    sumFirst n (m + 1) ≤ W + (r + 1) * t m := by
  induction m with
  | zero =>
    have ht := Nat.mul_le_mul_right (t 0) (show 1 ≤ r + 1 by omega)
    rw [Nat.one_mul] at ht
    simpa [sumFirst, List.range_succ] using
      Nat.le_trans trace.first_bound (Nat.add_le_add_left ht W)
  | succ m ih =>
    have hprefix : ColorTrace r W m t n :=
      ⟨trace.first_bound, fun i hi => trace.cost_mono i (by omega),
        fun i hi => trace.length_growth i (by omega), fun i hi => trace.min_bound i (by omega)⟩
    have hprior := ih hprefix
    have hm := Nat.lt_succ_self m
    have hlast := destination_bound (trace.length_growth m hm) (trace.min_bound m hm)
    have hsum : (r + 1) * t m + (r + 1) * (t (m + 1) - t m) = (r + 1) * t (m + 1) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (trace.cost_mono m hm)]
    rw [sum_first_succ]
    omega

private theorem sum_first_bound (f : Nat → Nat) (s U : Nat) (h : ∀ i, i < s → f i ≤ U) :
    sumFirst f s ≤ s * U := by
  induction s with
  | zero => simp [sumFirst]
  | succ s ih =>
    rw [sum_first_succ, Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h s (Nat.lt_succ_self s))

/-- Sum the bounds for `s` nonempty color classes, each ending at cost at most `V`. -/
theorem color_sum_bound {r W V s : Nat} (m : Nat → Nat) (t n : Nat → Nat → Nat)
    (traces : ∀ i, i < s → ColorTrace r W (m i) (t i) (n i))
    (hfinal : ∀ i, i < s → t i (m i) ≤ V) :
    sumFirst (fun i => sumFirst (n i) (m i + 1)) s ≤ s * (W + (r + 1) * V) := by
  apply sum_first_bound
  intro i hi
  exact Nat.le_trans (color_bound (traces i hi))
    (Nat.add_le_add_left (Nat.mul_le_mul_left (r + 1) (hfinal i hi)) W)

/-- For the reverse construction, every target y ≥ 5 has an odd predecessor
in the fixed phase 3 modulo four. -/
def pred3 (y : Nat) : Nat := 4 * (y / 10) + 3

def offset3 (y : Nat) : Int := 2 * (y : Int) - 5 * pred3 y

theorem reverse_step (y : Nat) (hy : 5 ≤ y) :
    3 ≤ pred3 y ∧ pred3 y % 4 = 3 ∧ 5 * pred3 y ≤ 4 * y ∧
    -15 ≤ offset3 y ∧ offset3 y ≤ 3 ∧ offset3 y % 2 = 1 ∧
    5 * (pred3 y : Int) + offset3 y = 2 * (y : Int) := by
  unfold offset3 pred3
  omega

theorem descending_step (j : Nat) :
    (2^(j+1) + 1) + 1 = 2 * (2^j + 1) := by
  rw [Nat.pow_succ]
  omega

/-- At scale q a common divisor d covering 1/q of the bit length
converts a nonzero signed mismatch into a bound for one endpoint. -/
theorem divisor_charge {q n cost d : Nat} {delta : Int}
    (hd : (d : Int) ∣ delta) (hne : delta ≠ 0)
    (hsize : delta.natAbs < 2^cost)
    (hcover : 2^n ≤ d^q) :
    n ≤ q*cost := by
  have hdiv : d ≤ delta.natAbs := by
    obtain ⟨z, hz⟩ := hd
    have hz0 : z ≠ 0 := by intro h; rw [hz, h, Int.mul_zero] at hne; contradiction
    rw [hz, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hz0)
  have hc := Nat.le_trans hcover (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_of_le_of_lt hdiv hsize)) q)
  rw [← Nat.pow_mul, Nat.mul_comm cost] at hc
  exact Nat.le_of_not_gt fun h => (Nat.not_lt_of_ge hc) (Nat.pow_lt_pow_right (by decide) h)

end Collatz.Polymaps.SupportCost
