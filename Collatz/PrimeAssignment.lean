import Collatz.SharpCylinder

/-! Exact aggregate cost of retaining each prime at a single observation. -/
namespace Collatz.PrimeAssignment
open DiagonalProduct SharpCylinder

def common (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (common f n) (f n)

def without (i : Nat) (f : Nat → Nat) (j : Nat) := if i = j then 1 else f j

def row (f : Nat → Nat) (i n : Nat) :=
  DiagonalProduct.block (without i (fun j => Nat.gcd (f i) (f j))) n

private theorem multiples (f : Nat → Nat) (n b K : Nat) :
    common f n * b ∣ K ↔ b ∣ K ∧ ∀ i < n, f i * b ∣ K := by
  induction n with
  | zero => simp [common]
  | succ n ih =>
    rw [common, ← Nat.lcm_mul_right, Nat.lcm_dvd_iff, ih]
    rw [and_assoc, and_congr_right_iff]
    intro _
    constructor
    · rintro ⟨h,l⟩ i hi
      by_cases e : i = n
      · exact e.symm ▸ l
      exact h i (by omega)
    exact fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩

private theorem split (f : Nat → Nat) {i n : Nat} (hi : i < n) :
    DiagonalProduct.block f n = f i * DiagonalProduct.block (without i f) n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [DiagonalProduct.block, DiagonalProduct.block]
    by_cases h : i = n
    · subst i
      have u : DiagonalProduct.block (without n f) n = DiagonalProduct.block f n := by
        apply Nat.dvd_antisymm <;> apply block_dvd <;> intro i hi <;>
          simp [without, show n ≠ i by omega]
      rw [u]
      simp [without, Nat.mul_comm]
    rw [ih (by omega), Nat.mul_assoc]
    simp [without, h]

private theorem full (f : Nat → Nat) {i n : Nat} (hi : i < n) :
    DiagonalProduct.block (fun j => Nat.gcd (f i) (f j)) n = f i * row f i n := by
  rw [split _ hi, Nat.gcd_self]
  rfl

theorem row_dvd {f : Nat → Nat} {n i : Nat} (hi : i < n) (pos : 0 < f i) :
    common f n * row f i n ∣ DiagonalProduct.block f n := by
  rw [multiples]
  constructor
  · apply block_dvd
    intro j _
    unfold without
    split
    · exact Nat.one_dvd _
    exact Nat.gcd_dvd_right ..
  intro j hj
  apply Nat.dvd_of_mul_dvd_mul_left pos
  rw [Nat.mul_left_comm, ← full f hi, split (fun k => Nat.gcd (f i) (f k)) hj,
    split f hj, Nat.mul_left_comm (f i)]
  apply Nat.mul_dvd_mul_left
  apply Nat.mul_dvd_mul
  · exact Nat.gcd_dvd_left ..
  apply block_dvd
  intro k _
  unfold without
  split
  · exact Nat.dvd_refl _
  exact Nat.gcd_dvd_right ..

theorem aggregate {f : Nat → Nat} {n K : Nat} (pos : ∀ i, 0 < f i) :
    DiagonalProduct.block f (n+1) ∣ common f (n+1) * K ↔ ∀ i ≤ n, row f i (n+1) ∣ K := by
  have hc : ∀ t, 0 < common f t := by
    intro t
    induction t with
    | zero => exact Nat.zero_lt_one
    | succ t ih => exact Nat.lcm_pos ih (pos t)
  constructor
  · intro h i hi
    exact Nat.dvd_of_mul_dvd_mul_left (hc _)
      (Nat.dvd_trans (row_dvd (Nat.lt_succ_of_le hi) (pos i)) h)
  intro h
  have r (i : Nat) (hi : i ≤ n) :
      DiagonalProduct.block (fun j => Nat.gcd (f i) (f j)) (n+1) ∣ common f (n+1) * K := by
    rw [full f (Nat.lt_succ_of_le hi)]
    have u := (multiples f (n+1) 1 _).mp (Nat.dvd_refl _) |>.2 i (Nat.lt_succ_of_le hi)
    simp only [Nat.mul_one] at u
    exact Nat.mul_dvd_mul u (h i hi)
  have col (j : Nat) (hj : j ≤ n) :
      DiagonalProduct.block (fun i => Nat.gcd (f i) (f j)) (n+1) ∣ common f (n+1) * K := by
    apply Nat.dvd_trans _ (r j hj)
    exact block_dvd fun i _ => by rw [Nat.gcd_comm]; exact Nat.dvd_refl _
  simpa only [Nat.gcd_self] using pivot (block_pos pos _) r col

private theorem entry {f : Nat → Nat} {n i : Nat} (hi : i < n) :
    f i ∣ DiagonalProduct.block f n := by
  rw [split f hi]
  exact Nat.dvd_mul_right ..

/-- The LCM of the off-diagonal row products is the least uniform cost
of the prime assignment. The observations may be on just one trajectory. -/
theorem cylinder {x k n K : Nat} {p : Nat → Site} (hx : 0 < x)
    (cuts : ∀ i ≤ n, (p i).1 ≤ k)
    (valid : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → Valid x k (p i) (p j)) :
    (∀ z, SharpCylinder.product x k z p n ∣ common (fun i => readAt x k z (p i)) (n+1) * K) ↔
    ∀ i ≤ n, DiagonalProduct.block (without i (fun j => certificate x k (p i) (p j))) (n+1) ∣ K := by
  let f := fun z i => readAt x k z (p i)
  have pos (z i : Nat) : 0 < f z i := run_pos _ _ (by omega)
  constructor
  · intro h i hi
    let D := without i (fun j => certificate x k (p i) (p j))
    have units (b : Nat) (hb : b ≤ n+1) : Nat.Coprime (DiagonalProduct.block D b) 6 := by
      induction b with
      | zero => exact Nat.coprime_one_left _
      | succ b ih =>
        rw [DiagonalProduct.block]
        apply (ih (by omega)).mul_left
        unfold D without
        split
        · exact Nat.coprime_one_left _
        · rename_i ne
          exact (certified (valid i hi b (by omega) ne) 0).unit
    obtain ⟨z,hz⟩ := freeSite x k (p i) (cuts i hi) _ (units (n+1) (by omega))
    apply Nat.dvd_trans _ ((aggregate (pos z)).mp (h z) i hi)
    apply block_dvd
    intro j hj
    have d := Nat.dvd_trans (entry (f := D) hj) hz
    unfold D without at d
    unfold without
    split
    · exact Nat.dvd_refl _
    · rename_i ne
      rw [ite_eq_right ne] at d
      exact Nat.dvd_gcd d ((certified (valid i hi j (by omega) ne) z).transfer.mp d)
  intro h z
  apply (aggregate (pos z)).mpr
  intro i hi
  apply Nat.dvd_trans _ (h i hi)
  apply block_dvd
  intro j hj
  unfold without
  split
  · exact Nat.dvd_refl _
  · rename_i ne
    exact (certified (valid i hi j (by omega) ne) z).bound

end Collatz.PrimeAssignment
