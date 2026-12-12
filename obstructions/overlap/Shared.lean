import obstructions.overlap.Joint

namespace Collatz.Joint
open Grouping Progressions

private theorem powers {g x y : Nat} (h : EqMod g x y) (n : Nat) :
    EqMod g (x^n) (y^n) := by
  induction n with
  | zero => simp [EqMod]
  | succ n ih => rw [Nat.pow_succ,Nat.pow_succ]; exact ih.mul h

private theorem strip {g A B i j k l N M : Nat}
    (p : g.Coprime 2) (q : g.Coprime 3)
    (a : i ≤ j+N) (b : j ≤ i+N)
    (h : EqMod g (2^i*3^k*A) (2^j*3^l*B))
    (lt : 2^j*3^l*B < 2^i*3^k*A)
    (le : 2^i*3^k*A ≤ M*(2^j*3^l*B)) :
    g ≤ 2^N * (A+M*B) := by
  let F := 2^min i j * 3^min k l
  have pos : 0<F := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have cp : g.Coprime F := (p.pow_right _).mul_right (q.pow_right _)
  have f : F ∣ 2^i*3^k*A := by simpa [F] using Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.pow_dvd_pow 2 (Nat.min_le_left i j)) (Nat.pow_dvd_pow 3 (Nat.min_le_left k l))) (Nat.one_dvd A)
  have r : F ∣ 2^j*3^l*B := by simpa [F] using Nat.mul_dvd_mul (Nat.mul_dvd_mul
    (Nat.pow_dvd_pow 2 (Nat.min_le_right i j)) (Nat.pow_dvd_pow 3 (Nat.min_le_right k l))) (Nat.one_dvd B)
  have z := Nat.le_of_dvd (Nat.sub_pos_of_lt lt)
    (cp.mul_dvd_of_dvd_of_dvd ((EqMod.diff (Nat.le_of_lt lt)).mp h) (Nat.dvd_sub f r))
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_comm (2^N * _) F,Nat.mul_add (2^N),Nat.mul_add F]
  have o : 2^i ≤ 2^min i j * 2^N := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have w : 2^j ≤ 2^min i j * 2^N := by
    rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  by_cases u : k ≤ l
  · have m := Nat.mul_le_mul_right (3^k*A) o
    rw [← Nat.mul_assoc] at m
    apply Nat.le_trans (Nat.le_trans (Nat.le_trans z (Nat.sub_le ..)) m)
    apply Nat.le_trans _ (Nat.le_add_right ..)
    unfold F
    rw [Nat.min_eq_left u]
    exact Nat.le_of_eq (by ac_rfl)
  have m := Nat.mul_le_mul_left M (Nat.mul_le_mul_right (3^l*B) w)
  rw [← Nat.mul_assoc (2^j)] at m
  apply Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans z (Nat.sub_le ..)) le) m)
  apply Nat.le_trans _ (Nat.le_add_left ..)
  unfold F
  rw [Nat.min_eq_right (by omega : l ≤ k)]
  exact Nat.le_of_eq (by ac_rfl)

private theorem rearrange (s u d b x c : Nat) :
    (2^s*u)^d*(3^b*x)^c = 2^(d*s)*3^(c*b)*(u^d*x^c) := by
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm s d,Nat.mul_comm b c]
  ac_rfl

/-- At a resonant cut the common divisor costs only the heights of
the three orbit values, provided the indicated ratio lies in (1,M]. -/
theorem shared {x s r T y d c N M : Nat}
    (ox : x%2=1) (ps : 0<s) (endpt : 2^(s+r)*run x (s+r)=2^T*y)
    (a : d*s ≤ c*T+N) (b : c*T ≤ d*s+N)
    (lt : (2^T*y)^c*(3^odds x s*x)^d <
          (2^s*run x s)^d*(3^odds x (s+r)*x)^c)
    (le : (2^s*run x s)^d*(3^odds x (s+r)*x)^c ≤
          M*((2^T*y)^c*(3^odds x s*x)^d)) :
    (offset x s).gcd (offset (run x s) r) ≤
      2^N * (run x s ^ d * x^c + M*(y^c*x^d)) := by
  let g := (offset x s).gcd (offset (run x s) r)
  have f : g ∣ offset x s := Nat.gcd_dvd_left ..
  have h : g ∣ offset (run x s) r := Nat.gcd_dvd_right ..
  have o : offset x s%2=1 ∧ offset x s%3≠0 := by
    have := Grouping.unit x s
    cases s with
    | zero => omega
    | succ k =>
      rw [odds,ox] at this
      rw [offset,ox,Nat.one_mul]
      have := odd_pow (odds (step x) k)
      rw [offset,ox,Nat.one_mul] at *
      omega
  have add (A B : Nat) (dv : g ∣ B) : EqMod g (A+B) A := by
    rw [EqMod,Nat.add_mod,Nat.mod_eq_zero_of_dvd dv,Nat.add_zero,Nat.mod_mod]
  have z : EqMod g (2^s*run x s) (3^odds x s*x) := by
    rw [identity]; exact add _ _ f
  have w : EqMod g (2^T*y) (3^odds x (s+r)*x) := by
    rw [← endpt,← finish,odds_add]
    exact (add _ _ (Nat.dvd_trans h (Nat.dvd_mul_left ..))).trans
      (add _ _ (Nat.dvd_trans f (Nat.dvd_mul_left ..)))
  have eq := (powers z d).mul (powers w.symm c)
  rw [Nat.mul_comm ((3^odds x s*x)^d)] at eq
  rw [rearrange,rearrange] at eq lt le
  exact strip (Nat.Coprime.coprime_dvd_left f (unit2 o.1))
    (Nat.Coprime.coprime_dvd_left f (unit3 o.2)) a b eq lt le

end Collatz.Joint
