import Collatz.Growth
import Collatz.Mirror

namespace Collatz.Centered

theorem plus (x : Nat) : 2*(2*step x+1)=3^(x%2)*(2*x+1)+1 := by
  unfold step; split
  · rename_i h; rw [h]; omega
  rw [show x%2=1 by omega]; omega

theorem minus {y : Nat} (p : 0<y) :
    2*(2*Mirror.step y-1)+1=3^(y%2)*(2*y-1) := by
  unfold Mirror.step; split
  · rename_i h; rw [h]; omega
  rw [show y%2=1 by omega]; omega

/-- Numerator of the real mirror initial value with terminal value 1,
over the denominator 3^(odds x t). -/
def back (x : Nat) : Nat → Nat
  | 0 => 1
  | t+1 => 2*back (step x) t + 3^odds (step x) t

theorem balance (x t : Nat) :
    3^odds x t*(2*x+1)+back x t=2^t*(2*run x t+2) := by
  induction t generalizing x with
  | zero => simp [odds,run,back]
  | succ t ih =>
    rw [odds,back,run,Nat.pow_add,Nat.mul_comm (3^(x%2)),Nat.mul_assoc,
      Nat.pow_succ',Nat.mul_assoc,← ih, Nat.mul_add 2,
      Nat.mul_left_comm 2 (3^_)]
    rw [plus,Nat.mul_add (3^odds (step x) t) _ 1,Nat.mul_one]
    omega

theorem lower (x t : Nat) : 2^t ≤ back x t := by
  induction t generalizing x with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [back,Nat.pow_succ']; exact Nat.le_trans (Nat.mul_le_mul_left 2 (ih _)) (Nat.le_add_right ..)

theorem upper (x t : Nat) : back x t + 3^odds x t ≤ 2^(t+1)*3^odds x t := by
  induction t generalizing x with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [back,odds,Nat.pow_add,show 2^(t+1+1)=2*2^(t+1) by rw [Nat.pow_succ'],Nat.mul_assoc]
    have h := ih (step x)
    have m := Nat.le_mul_of_pos_left (3^odds (step x) t)
      (Nat.pow_pos (by decide : 0<3) : 0<3^(x%2))
    have z := Nat.mul_le_mul_left (2^(t+1)) m
    have d := Nat.le_mul_of_pos_left (3^(x%2)*3^odds (step x) t-3^odds (step x) t)
      (Nat.two_pow_pos (t+1))
    rw [Nat.mul_sub] at d
    omega

def Bounded (n B : Nat) :=
  ∀ i t, back (run n i) t ≤ B*3^odds (run n i) t

def Doubles (n W : Nat) :=
  ∀ i, 2*2^W ≤ 3^odds (run n i) W

theorem linear {n B : Nat} (h : Bounded n B) (t i : Nat) :
    (t+1)*2^t ≤ 2*(B*back (run n i) t) := by
  induction t generalizing i with
  | zero => have := h i 0; simp [odds,back] at *; omega
  | succ t ih =>
    have e : step (run n i)=run n (i+1) := (run_add n i 1).symm
    rw [back,e,Nat.mul_add,Nat.mul_left_comm B,Nat.succ_mul,Nat.pow_succ',
      Nat.mul_left_comm (t+1)]
    have := ih (i+1)
    have := Nat.le_trans (lower _ _) (h (i+1) t)
    omega

theorem doubles_of_bounded {n B : Nat} (h : Bounded n B) : Doubles n (4*(B*B)) := by
  intro i
  let W := 4*(B*B)
  have f := Nat.le_trans (linear h W i) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left B (h i W)))
  have p := h 0 0
  simp [back,odds] at p
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*(B*B) from
    Nat.mul_pos (by decide) (Nat.mul_pos p p))
  rw [← Nat.mul_assoc (2*(B*B)),Nat.mul_right_comm 2 (B*B) 2]
  rw [← Nat.mul_assoc B,← Nat.mul_assoc 2] at f
  exact Nat.le_trans (Nat.mul_le_mul_right _ (show 2*2*(B*B)≤W+1 by unfold W; omega)) f

theorem join_bound (x t s : Nat) :
    back x (t+s) ≤ 3^odds (run x t) s*back x t + 2^t*back (run x t) s := by
  induction t generalizing x with
  | zero => simp [back,run]
  | succ t ih =>
    rw [Nat.succ_add,back,back,run,odds_add,Nat.pow_add,
      Nat.pow_succ',Nat.mul_assoc 2 (2^t),Nat.mul_add (3^_),Nat.mul_left_comm (3^_) 2,
      Nat.mul_comm (3^odds (step x) t)]
    have := ih (step x)
    omega

theorem bounded_of_doubles {n W : Nat} (h : Doubles n W) : Bounded n (2*2^(W+1)) := by
  intro i t
  induction t using Nat.strongRecOn generalizing i with
  | ind t ih =>
    by_cases small : t≤W
    · have l := Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_succ small)
      exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (upper _ _)
        (Nat.mul_le_mul_right _ (by omega)))
    have pw : 0<W := by
      by_cases p : W=0
      · subst W; have := h 0; simp [odds] at this
      omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge small))
    apply Nat.le_trans (join_bound _ W s)
    rw [odds_add]
    have a := Nat.mul_le_mul_left (3^odds (run (run n i) W) s)
      (Nat.le_trans (Nat.le_add_right ..) (upper (run n i) W))
    have b := ih s (by omega) (i+W)
    rw [run_add] at b
    have d := Nat.mul_le_mul_left (2^W) b
    rw [show ∀ z, 2^W*(2*2^(W+1)*z)=2*2^W*(2^(W+1)*z) from fun z => by ac_rfl] at d
    have e := Nat.le_trans d (Nat.mul_le_mul_right _ (h i))
    rw [Nat.pow_add 3,Nat.mul_assoc 2]
    rw [Nat.mul_left_comm _ (2^(W+1)), Nat.mul_comm (3^odds (run (run n i) W) s) (3^_)] at a
    rw [Nat.mul_left_comm] at e
    omega

theorem equivalence (n : Nat) : (∃ B, Bounded n B) ↔ ∃ W, Doubles n W :=
  ⟨fun ⟨_,h⟩ => ⟨_,doubles_of_bounded h⟩,fun ⟨_,h⟩ => ⟨_,bounded_of_doubles h⟩⟩

theorem escape {n W : Nat} (h : Doubles n W) : Escapes n := by
  have grow (i : Nat) : run n i < run n (i+W) := by
    rw [run_add]
    have m := Nat.mul_le_mul_right (2*run n i+1) (h i)
    have l := lower (run n i) W
    have := Nat.two_pow_pos W
    rw [Nat.mul_comm 2 (2^W),Nat.mul_assoc] at m
    have b := balance (run n i) W
    have f : 2^W*(2*(2*run n i+1)) < 2^W*(2*run (run n i) W+2) := by omega
    have := Nat.lt_of_mul_lt_mul_left f
    omega
  intro i j l e
  obtain ⟨B,hB⟩ := repeat_bound _ _ _ l e
  have many (k : Nat) : k≤run n (W*k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [Nat.mul_succ]
      exact Nat.lt_of_le_of_lt ih (grow _)
  have := Nat.le_trans (many (B+1)) (hB _)
  omega

def MirrorDoubles (n W : Nat) :=
  ∀ i, 2*2^W ≤ 3^Mirror.odds (Mirror.run n i) W

theorem mirror_repeat {n W : Nat} (e : Mirror.run n W=n)
    (u : 2*2^W ≤ 3^Mirror.odds n W) : MirrorDoubles n W := by
  intro i
  have h := Mirror.odds_add n W i
  rw [e,Nat.add_comm W,Mirror.odds_add] at h
  rwa [show Mirror.odds (Mirror.run n i) W=Mirror.odds n W by omega]

set_option maxRecDepth 4096 in
theorem controls : MirrorDoubles 1 2 ∧ MirrorDoubles 5 18 ∧ MirrorDoubles 17 121 := by
  exact ⟨mirror_repeat (by decide) (by decide),mirror_repeat (by decide) (by decide),
    mirror_repeat (by decide) (by decide)⟩

end Collatz.Centered
