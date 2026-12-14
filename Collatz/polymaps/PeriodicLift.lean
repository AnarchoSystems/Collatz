import Std

namespace Collatz.Polymaps.PeriodicLift

/-- A periodic integer-valued sequence inherits every positive period of its
first-difference sequence. -/
theorem lift (z : Nat → Int) (m p : Nat) (hm : 0 < m) (_hp : 0 < p)
    (period : ∀ i, z (i + m) = z i)
    (inc : ∀ i, z (i + 1 + p) - z (i + p) = z (i + 1) - z i)
    (i : Nat) : z (i + p) = z i := by
  have fixed : ∀ j, z (j + p) - z j = z p - z 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h := inc j
      change z (j + 1 + p) - z (j + 1) = z p - z 0
      omega
  have back : ∀ k : Nat, z (k * m) = z 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, period, ih]
  have upper : ¬ (z p > z 0) := by
    intro sign
    have drift : ∀ k : Nat, z (k * p) ≥ z 0 + (k : Int) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have step := fixed (k * p)
        rw [Nat.succ_mul]
        omega
    have h := drift m
    rw [Nat.mul_comm m p, back] at h
    omega
  have lower : ¬ (z p < z 0) := by
    intro sign
    have drift : ∀ k : Nat, z (k * p) ≤ z 0 - (k : Int) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have step := fixed (k * p)
        rw [Nat.succ_mul]
        omega
    have h := drift m
    rw [Nat.mul_comm m p, back] at h
    omega
  have hi := fixed i
  omega

def linear (i : Nat) : Int := i

/-- The linear sequence has periodic first differences for every proposed
period. -/
theorem linear_increment_period (p i : Nat) :
    linear (i + 1 + p) - linear (i + p) =
      linear (i + 1) - linear i := by
  unfold linear
  omega

/-- Positive proposed periods do not preserve the linear sequence itself. -/
theorem linear_not_periodic {p : Nat} (hp : 0 < p) :
    linear (0 + p) ≠ linear 0 := by
  unfold linear
  omega

end Collatz.Polymaps.PeriodicLift
