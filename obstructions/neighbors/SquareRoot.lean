import obstructions.neighbors.Horizon

/-!
A square-root obstruction to short observations, even if either neighbor
counts as a successful meeting and time offsets are allowed.
-/
namespace Collatz.SquareRoot
open Horizon Boundaries

-- With h steps remaining, use a truncated cubic of the positive lead.
def value (R h d : Nat) := R^2*d - (d^3 + 3*h*d)

theorem bounded (R h d : Nat) : value R h d ≤ R^2*R := by
  unfold value
  rcases Nat.le_total d R with l|l
  · have := Nat.mul_le_mul_left (R^2) l; omega
  have := Nat.mul_le_mul_right d (Nat.pow_le_pow_left l 2)
  rw [Nat.pow_succ d 2]; omega

theorem motion (R h d : Nat) :
    2*value R (h+1) (d+1) ≤ value R h d + value R h (d+2) := by
  have cubic : d^3+(d+2)^3 = 2*(d+1)^3+6*(d+1) := by grind
  unfold value
  rw [Nat.mul_add (R^2),Nat.mul_add (R^2) d 2,Nat.mul_add 3 h,
    Nat.add_mul (3*h),Nat.mul_add (3*h),Nat.mul_add (3*h)]
  omega

theorem lift_value (R h x y a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
    2*value R (h+1) (y-x) ≤
      value R h (y+b-(x+a)) + value R h (y+(1-b)-(x+(1-a))) := by
  by_cases z : y ≤ x
  · rw [Nat.sub_eq_zero_of_le z]; simp [value]
  by_cases e : a = b
  · rw [show y+b-(x+a) = y-x by omega,show y+(1-b)-(x+(1-a)) = y-x by omega]
    unfold value
    rw [Nat.mul_add 3 h,Nat.add_mul (3*h)]; omega
  obtain ⟨d,r⟩ := Nat.exists_eq_add_of_le (show 1 ≤ y-x by omega)
  rw [r,Nat.add_comm 1]
  by_cases f : a = 1
  · rw [show y+b-(x+a) = d by omega,show y+(1-b)-(x+(1-a)) = d+2 by omega]
    exact motion ..
  rw [show y+b-(x+a) = d+2 by omega,show y+(1-b)-(x+(1-a)) = d by omega,Nat.add_comm (value _ _ _)]
  exact motion ..

def mass (R h i t : Nat) :=
  if run (2*i) t = run (2*i+2) t ∧ odds (2*i) t = odds (2*i+2) t then
    value R h (odds (2*i+1) t - odds (2*i) t)
  else 0

theorem split_mass (R h i k : Nat) :
    2*mass R (h+1) i (k+1) ≤ mass R h i (k+2) + mass R h (i+2^k) (k+2) := by
  let t := k+1
  have next (x j : Nat) : odds x (j+1) = odds x j + run x j%2 := by
    rw [odds_add,odds,odds,Nat.add_zero]
  have lift (x : Nat) : run (x+2^t) t = run x t + 3^(odds x t) := by
    simpa using affine x 1 t
  change 2*mass R (h+1) i t ≤ mass R h i (t+1) + mass R h (i+2^k) (t+1)
  unfold mass
  by_cases e : run (2*i) t = run (2*i+2) t ∧ odds (2*i) t = odds (2*i+2) t
  case neg => rw [ite_eq_right e]; simp
  rw [ite_eq_left e,Nat.mul_add 2 i,show 2*2^k = 2^t from Nat.pow_succ'.symm,
    Nat.add_right_comm _ (2^t) 1,Nat.add_right_comm _ (2^t) 2]
  have u : run (2*i) (t+1) = run (2*i+2) (t+1) ∧ odds (2*i) (t+1) = odds (2*i+2) (t+1) := by
    rw [run_add,run_add (2*i+2),next _ t,next _ t,e.1,e.2]
    exact ⟨rfl,rfl⟩
  have v : run (2*i+2^t) (t+1) = run (2*i+2+2^t) (t+1) ∧
      odds (2*i+2^t) (t+1) = odds (2*i+2+2^t) (t+1) := by
    rw [run_add,run_add (2*i+2+2^t),lift,lift,Horizon.flip,Horizon.flip,e.1,e.2]
    exact ⟨rfl,rfl⟩
  rw [ite_eq_left u,ite_eq_left v,Horizon.flip,Horizon.flip,next _ t,next _ t]
  exact lift_value _ _ _ _ _ _ (by omega) (by omega)

theorem reserve (R h k : Nat) (l : 3 ≤ k) (p : 6*(h+k) ≤ R^2) :
    R^2*2^k ≤ 8*total (fun i => mass R h i (k+1)) 1 (2^k) := by
  induction l generalizing h with
  | refl =>
    have w : R^2 ≤ mass R h 4 4 := by
      change R^2 ≤ R^2*2 - (2^3 + 3*h*2)
      omega
    change R^2*8 ≤ 8*total (fun i => mass R h i 4) 1 8
    simp only [total,show 1+3 = 4 by decide]; omega
  | @step k l ih =>
    have g := ih (h+1) (by omega)
    rw [show 2^(k+1) = 2*2^k from Nat.pow_succ',Nat.two_mul,split_total]
    have w (n : Nat) : 2*total (fun i => mass R (h+1) i (k+1)) 1 n ≤
        total (fun i => mass R h i (k+2)) 1 n +
        total (fun i => mass R h i (k+2)) (1+2^k) n := by
      induction n with
      | zero => simp [total]
      | succ n a =>
        have u := split_mass R h (1+n) k
        rw [Nat.add_right_comm 1 n] at u
        simp only [total]; omega
    specialize w (2^k)
    rw [Nat.mul_add,show k.succ+1 = k+2 from rfl]
    omega

theorem weighted (R k i n : Nat) :
    n*mass R 0 i (k+1) ≤ R^2*R*total
      (fun j => separated (i+2^k*j) (k+1)) 0 (n+4*(k+2)) := by
  by_cases z : mass R 0 i (k+1) = 0
  · rw [z,Nat.mul_zero]; omega
  unfold mass at z ⊢
  split at z
  · rename_i h
    have d : odds (2*i+1) (k+1) ≠ odds (2*i) (k+1) := by
      intro e
      simp [value,e] at z
    rw [ite_eq_left h,Nat.mul_comm n]
    exact Nat.mul_le_mul (bounded ..) (column_count _ _ _ d (h.2 ▸ d))
  contradiction

theorem root_score (N k R : Nat) (l : 3 ≤ k) (p : 6*k ≤ R^2)
    (big : 2^k*(8*(k+2)) ≤ N) : N ≤ 24*R*score N (k+1) := by
  rw [show 24*R = 3*(8*R) by omega]
  apply extend_score _ _ _ big
  intro n
  have a := sum_mono 1 (2^k) (fun i => weighted R k i n)
  rw [sum_scale,sum_scale,rectangle (fun i => separated i (k+1))] at a
  have u := reserve R 0 k l (by omega)
  have w := Nat.le_trans (Nat.mul_le_mul_left n u)
    (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left 8 a)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < R^2 by omega)
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl))
    (Nat.le_trans w (Nat.le_of_eq (by unfold score; ac_rfl)))

theorem square_score (N k : Nat) (l : 3 ≤ k) (big : 2^k*(8*(k+2)) ≤ N) :
    N^2 ≤ 6912*k*(score N (k+1))^2 := by
  let R := (6*k).sqrt+1
  have p := Nat.lt_succ_sqrt (6*k)
  have q : R^2 ≤ 12*k := by
    have e := Nat.sqrt_le (6*k)
    let r := (6*k).sqrt
    change 6*k < (r+1)*(r+1) at p
    have h : 3 ≤ r := by
      by_cases w : r < 3
      · have := Nat.mul_le_mul (show r+1 ≤ 3 by omega) (show r+1 ≤ 3 by omega)
        omega
      omega
    have a := Nat.mul_le_mul_left r h
    change (r+1)^2 ≤ _
    change r*r ≤ 6*k at e
    rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega
  have d := Nat.pow_le_pow_left (root_score N k R l
    (by rw [Nat.pow_two]; exact Nat.le_of_lt p) big) 2
  rw [Nat.mul_pow,Nat.mul_pow] at d
  exact Nat.le_trans d (Nat.mul_le_mul_right _ (by omega))

-- A witness to the logarithmic test must outlast the short window
-- once the scale exponent i has passed the constant-dependent cutoff.
theorem deadline (i k C : Nat) (l : 3 ≤ k)
    (big : 2^k*(8*(k+2)) ≤ 2^i)
    (hit : i^2*score (2^i) (k+1) ≤ C*2^i) :
    i^3 ≤ 6912*C^2 := by
  have a : k ≤ i := by
    have w := Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega : 0 < 8*(k+2))) big
    exact Nat.le_of_not_gt (fun e => Nat.not_lt_of_ge w (Nat.pow_lt_pow_right (by decide) e))
  have p := square_score _ _ l big
  have q := Nat.pow_le_pow_left hit 2
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul] at q
  have e := Nat.mul_le_mul_left (i^4) p
  have w := Nat.mul_le_mul_left (6912*k) q
  rw [Nat.mul_left_comm] at e
  have d := Nat.le_trans e w
  rw [← Nat.mul_assoc] at d
  have v := Nat.le_of_mul_le_mul_right d (Nat.pow_pos (Nat.pow_pos (by decide)))
  have g := Nat.le_trans v (Nat.mul_le_mul_right (C^2) (Nat.mul_le_mul_left 6912 a))
  rw [Nat.pow_succ i 3,Nat.mul_right_comm 6912] at g
  exact Nat.le_of_mul_le_mul_right g (by omega)

end Collatz.SquareRoot
