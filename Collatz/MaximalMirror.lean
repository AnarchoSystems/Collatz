import Collatz.Maximal
import Collatz.Mirror

namespace Collatz.Maximal
open Family

def bits (x : Nat) : Nat → List Bool
  | 0 => []
  | t+1 => decide (x%2=1) :: bits (Mirror.step x) t

theorem bit (x : Nat) : (decide (x%2=1)).toNat=x%2 := by
  rcases Nat.mod_two_eq_zero_or_one x with e|e <;> simp [e]

private theorem update (x : Nat) :
    2*Mirror.step x+x%2=3^(x%2)*x ∧ (0<x → 0<Mirror.step x) := by
  unfold Mirror.step
  split
  · rename_i h; rw [h]; omega
  rw [show x%2=1 by omega]; omega

private theorem recurse (x y t : Nat) (w : List Bool) (b : Bool) (p : x%2=b.toNat) :
    3^count (b::w)*x = 2^(t+1)*y + Family.correction (b::w) ↔
    3^count w*Mirror.step x = 2^t*y + Family.correction w := by
  rw [count,Family.correction,← p,Nat.pow_add,Nat.mul_comm (3^(x%2)),
    Nat.mul_assoc (3^count w),← (update x).1,Nat.mul_add,Nat.mul_left_comm (3^count w) 2,
    Nat.pow_succ',Nat.mul_assoc 2,Nat.mul_comm (x%2)]
  omega

theorem bits_spec (x t : Nat) : (bits x t).length=t ∧
    count (bits x t)=Mirror.odds x t ∧
    3^count (bits x t)*x = 2^t*Mirror.run x t + Family.correction (bits x t) := by
  induction t generalizing x with
  | zero => simp [bits,Mirror.odds,Mirror.run,count,Family.correction]
  | succ t ih =>
    obtain ⟨l,c,e⟩ := ih (Mirror.step x)
    rw [bits]
    exact ⟨by simp [l],by rw [count,bit,c,Mirror.odds],
      (recurse _ _ _ _ _ (bit x).symm).mpr e⟩

theorem force (w : List Bool) (x y : Nat)
    (e : 3^count w*x=2^w.length*y+Family.correction w) :
    Mirror.run x w.length=y ∧ Mirror.odds x w.length=count w := by
  induction w generalizing x with
  | nil => simpa [count,Family.correction,Mirror.run,Mirror.odds] using e
  | cons b w ih =>
    rw [List.length_cons] at e ⊢
    have p : x%2=b.toNat := by
      have m := congrArg (·%2) e
      rw [Family.correction,Nat.pow_succ',Nat.mul_assoc 2,Nat.mul_mod,odd_pow] at m
      have := odd_pow (count w)
      cases b <;> simp at m ⊢ <;> omega
    obtain ⟨r,o⟩ := ih _ ((recurse _ _ _ _ _ p).mp e)
    exact ⟨r,by rw [Mirror.odds,o,count,p]⟩

private def On (x : Nat) := x=5 ∨ x=7 ∨ x=10

private theorem next {x : Nat} (a : On x) : On (Mirror.step x) := by
  rcases a with rfl|rfl|rfl <;> unfold On <;> decide

private theorem keeps {x : Nat} (a : On x) (t : Nat) : On (Mirror.run x t) := by
  induction t generalizing x with
  | zero => exact a
  | succ t ih => exact ih (next a)

private theorem distinct {x z : Nat} (a : On x) (b : On z) (t : Nat)
    (e : Mirror.run z t = Mirror.run x t) : z=x := by
  induction t generalizing x z with
  | zero => exact e
  | succ t ih =>
    have h := ih (next a) (next b) e
    rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
      first | rfl | exact False.elim (by revert h; decide)

private theorem order {x z : Nat} (a : On x) (t : Nat)
    (e : Mirror.run z t = Mirror.run x t) :
    z * 20^Mirror.odds z t * 7^Mirror.odds x t ≤
      x * 20^Mirror.odds x t * 7^Mirror.odds z t := by
  induction t generalizing x z with
  | zero => rw [show z=x from e]; exact Nat.le_refl _
  | succ t ih =>
    by_cases b : On z
    · rw [distinct a b _ e]; exact Nat.le_refl _
    have hi : 5 ≤ z := by
      apply Nat.le_of_not_gt
      intro low
      have small (i : Nat) : Mirror.run z i < 5 := by
        clear e b
        induction i generalizing z with
        | zero => exact low
        | succ i g =>
          apply g (z:=Mirror.step z)
          unfold Mirror.step; split <;> omega
      have m := small (t+1)
      rw [e] at m
      have u := keeps a (t+1)
      unfold On at u; omega
    have lowX : (2*Mirror.step x)*7^(x%2) ≤ x*20^(x%2) := by
      rcases a with rfl|rfl|rfl <;> decide
    have highZ : z*20^(z%2) ≤ (2*Mirror.step z)*7^(z%2) := by
      have := (update z).1
      unfold On at b
      rcases Nat.mod_two_eq_zero_or_one z with m|m <;> rw [m] at this ⊢ <;> simp at this ⊢ <;> omega
    have g := Nat.mul_le_mul_left 2 (ih (next a) e)
    rw [Mirror.odds,Mirror.odds,Nat.pow_add,Nat.pow_add,Nat.pow_add,Nat.pow_add]
    calc
      _ = (z*20^(z%2)) * (20^Mirror.odds (Mirror.step z) t *
        (7^(x%2)*7^Mirror.odds (Mirror.step x) t)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ highZ
      _ = 2*(Mirror.step z * 20^Mirror.odds (Mirror.step z) t *
          7^Mirror.odds (Mirror.step x) t) * (7^(x%2)*7^(z%2)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ g
      _ = (2*Mirror.step x*7^(x%2)) * (20^Mirror.odds (Mirror.step x) t *
        (7^(z%2)*7^Mirror.odds (Mirror.step z) t)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ lowX
      _ = _ := by ac_rfl

/-- The nontrivial mirror cycle at 5 passes the ternary maximum
test at every depth, including arbitrarily many whole laps. -/
theorem mirror_passes (t : Nat) : MaximalWord (bits 5 t) := by
  intro v l c e
  obtain ⟨len,od,aff⟩ := bits_spec 5 t
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨j,r⟩ := (Progressions.EqMod.diff (Nat.le_of_lt bad)).mp e
  have pj : 0<j := Nat.pos_of_mul_pos_left (show 0<3^count (bits 5 t)*j by omega)
  have f : 3^count v*(5+j)=2^v.length*Mirror.run 5 t + Family.correction v := by
    rw [c,l,len,Nat.mul_add,aff]
    omega
  obtain ⟨a,b⟩ := force _ _ _ f
  rw [l,len] at a b
  rw [c,od] at b
  have q := order (x:=5) (Or.inl rfl) t a
  rw [b] at q
  have p := Nat.le_of_mul_le_mul_right q (Nat.pow_pos (by decide))
  have := Nat.le_of_mul_le_mul_right p (Nat.pow_pos (by decide))
  omega


private theorem expanding5 (t : Nat) (p : 0<t) :
    2^t < 3^Mirror.odds 5 t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t≤3
    · have : t=1 ∨ t=2 ∨ t=3 := by omega
      rcases this with rfl|rfl|rfl <;> decide
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 3≤t)
    rw [Mirror.odds_add,Mirror.cycle_5,Nat.pow_add,Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le (by decide : 2^3<3^Mirror.odds 5 3)
      (Nat.le_of_lt (ih i (by omega) (by omega))) (Nat.pow_pos (by decide))

/-- Arbitrarily large positive starts pass *every* maximum test
through the requested horizon, with strict expansion throughout. -/
theorem long_survivors (T B : Nat) :
    ∃ x>B, ∀ t≤T, trace 1 x (bits 5 t) (run x t) ∧ MaximalWord (bits 5 t) ∧
      (0<t → x < run x t) := by
  let k := B+11
  let x := 2^T*k-5
  have large := Nat.le_mul_of_pos_left k (show 0<2^T from Nat.pow_pos (by decide))
  have sx : x+5=2^T*k := by unfold x k at *; omega
  refine ⟨x,by unfold k at *; omega,fun t l => ?_⟩
  let q := 2^(T-t)*k
  have sq : x+5=2^t*q := by
    unfold q; rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_sub_of_le l,sx]
  have pq : 11≤q := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  let z := 3^Mirror.odds 5 t*q-Mirror.run 5 t
  have low := Nat.le_mul_of_pos_left q (show 0<3^Mirror.odds 5 t from Nat.pow_pos (by decide))
  have m : Mirror.run 5 t ≤ 10 := by have := Mirror.orbit_5 t; omega
  have sz : z+Mirror.run 5 t=3^Mirror.odds 5 t*q := by unfold z; omega
  obtain ⟨len,od,e⟩ := bits_spec 5 t
  rw [od] at e
  have g : 3^Mirror.odds 5 t*(x+5) = 2^t*(z+Mirror.run 5 t) := by
    rw [sq,sz,Nat.mul_left_comm]
  rw [Nat.mul_add,Nat.mul_add] at g
  have tr : trace 1 x (bits 5 t) z := realize rfl _ _ _ (by rw [len,od,Nat.one_mul]; omega)
  have r := returns _ tr
  rw [NearBudget.one,len] at r
  rw [r]
  refine ⟨tr,mirror_passes t,fun p => ?_⟩
  have u := Nat.mul_le_mul_right q (expanding5 t p)
  rw [Nat.succ_mul] at u
  omega

end Collatz.Maximal
