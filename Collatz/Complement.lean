import Collatz.Core
import Collatz.Mirror

namespace Collatz.Maximal

theorem complement_odds {z y i k : Nat} (eq : z+y=2^i*k) (p : 0<y) :
    odds z i=Mirror.odds y i := by
  suffices ∀ z y i k, z+y=2^i*k → 0<y → odds z i=Mirror.odds y i from this z y i k eq p
  clear eq p z y i k
  intro z y i
  induction i generalizing z y with
  | zero => intros; rfl
  | succ i ih =>
    intro k e p
    have f : 2*Mirror.step y + y%2=3^(y%2)*y := by
      unfold Mirror.step
      split
      · rename_i h; rw [h]; omega
      rw [show y%2=1 by omega]; omega
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    rw [odds,Mirror.odds,show z%2=y%2 by omega]
    apply congrArg (y%2+·)
    apply ih _ _ (3^(y%2)*k)
    · rw [Nat.mul_left_comm (2^i)]
      unfold step
      split
      · rw [show y%2=0 by omega] at f ⊢; omega
      rw [show y%2=1 by omega] at f ⊢; omega
    unfold Mirror.step; split <;> omega

theorem complement_run {z y i k : Nat} (eq : z+y=2^i*k) (p : 0<y) :
    run z i + Mirror.run y i=3^Mirror.odds y i*k := by
  suffices ∀ z y i, z+y=2^i*k → 0<y → run z i + Mirror.run y i=3^Mirror.odds y i*k from this z y i eq p
  clear eq p z y i
  intro z y i
  induction i generalizing z y k with
  | zero => simp [run,Mirror.run,Mirror.odds]; omega
  | succ i ih =>
    intro eq p
    have e : 2*Mirror.step y + y%2=3^(y%2)*y := by
      unfold Mirror.step
      split
      · rename_i h; rw [h]; omega
      rw [show y%2=1 by omega]; omega
    have q : 0<Mirror.step y := by unfold Mirror.step; split <;> omega
    rw [Nat.pow_succ',Nat.mul_assoc] at eq
    have f : step z + Mirror.step y = 2^i*(3^(y%2)*k) := by
      rw [Nat.mul_left_comm (2^i)]
      unfold step
      split
      · rw [show y%2=0 by omega] at e ⊢; omega
      rw [show y%2=1 by omega] at e ⊢; omega
    rw [run,Mirror.run,Mirror.odds,Nat.pow_add,Nat.mul_comm (3^(y%2)),
      Nat.mul_assoc]
    exact ih _ _ f q

end Collatz.Maximal
