import obstructions.certificate.Certificate

/- Optional finite check. Run after lake build with the pinned toolchain. -/
namespace Collatz.Distribution

def check (k : Nat) := decide (fresh .plus (2^k) (clock (k+2)) ≤ budget k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : ∀ i : Fin 11, check i = true := by decide +kernel

theorem finite (k : Nat) (p : k≤11) : Certificate .plus k := by
  induction k with
  | zero => exact base _
  | succ k ih =>
    apply double (ih (by omega))
    unfold Allowance
    exact of_decide_eq_true (checked ⟨k,p⟩)

#print axioms finite
end Collatz.Distribution
