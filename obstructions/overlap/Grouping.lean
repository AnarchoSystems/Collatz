import obstructions.sparse.SparseConsequences
import Collatz.Growth

/-! What happens if arbitrary stretches of the orbit are collapsed
to individual coordinates for the same product-of-linear-forms test? -/
namespace Collatz.Grouping

def offset (x : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => 2*offset (step x) t + x%2 * 3^(odds (step x) t)

theorem identity (x t : Nat) :
    2^t*run x t = 3^odds x t*x + offset x t := by
  induction t generalizing x with
  | zero => simp [run,odds,offset]
  | succ t ih =>
    rw [run,odds,offset,Nat.pow_succ',Nat.mul_assoc,ih,Nat.mul_add, Nat.mul_left_comm 2 (3^_)]
    have h : 2*step x=3^(x%2)*x+x%2 := by
      unfold step; split
      · rename_i p; rw [p]; omega
      rw [show x%2=1 by omega]; omega
    rw [h,Nat.mul_add,Nat.pow_add,← Nat.mul_assoc,Nat.mul_comm (3^(odds (step x) t)),
      Nat.mul_comm _ (x%2)]
    omega

theorem unit (x t : Nat) :
    (odds x t=0 ∧ offset x t=0) ∨ (0<odds x t ∧ offset x t%3 ≠ 0) := by
  induction t generalizing x with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ t ih =>
    rw [odds,offset]
    rcases ih (step x) with ⟨l,e⟩|⟨l,e⟩
    · rw [l,e,Nat.pow_zero]; omega
    obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le l
    rw [h,Nat.pow_add,Nat.pow_one,Nat.mul_left_comm (x%2) 3]
    omega

/-- Weight one for a zero offset. Otherwise strip all factors of 2.
There are no factors of 3 by unit. -/
def weight (x : Nat) : Nat → Nat
  | 0 => 1
  | t+1 => if x%2=0 then weight (step x) t else offset x (t+1)

theorem stripped (x t : Nat) :
    (offset x t=0 ∧ weight x t=1) ∨
    (∃ i : Nat, offset x t=2^i*weight x t ∧ weight x t%2=1 ∧ weight x t%3≠0) := by
  induction t generalizing x with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ t ih =>
    rw [weight]
    split
    · rename_i h
      rw [offset,h,Nat.zero_mul,Nat.add_zero]
      rcases ih (step x) with ⟨a,b⟩|⟨i,a,b,c⟩
      · exact Or.inl ⟨by omega,b⟩
      exact Or.inr ⟨i+1,by rw [a,Nat.pow_succ',Nat.mul_assoc],b,c⟩
    have e : offset x (t+1)%2=1 := by
      rw [offset,show x%2=1 by omega,Nat.one_mul]
      have := odd_pow (odds (step x) t)
      omega
    exact Or.inr ⟨0,by simp,e,by have := unit x (t+1); omega⟩

theorem charge (x t : Nat) : 3^odds x t ≤ 3*weight x t := by
  induction t generalizing x with
  | zero => simp [odds,weight]
  | succ t ih =>
    rw [odds,weight]
    split
    · rename_i h; rw [h,Nat.zero_add]; exact ih _
    rw [offset,show x%2=1 by omega,Nat.one_mul,Nat.pow_add,Nat.pow_one]
    omega

def product (x : Nat) : List Nat → Nat
  | [] => 1
  | t::ts => weight x t * product (run x t) ts

theorem lower (x : Nat) (ts : List Nat) :
    3^odds x ts.sum ≤ 3^ts.length * product x ts := by
  induction ts generalizing x with
  | nil => exact Nat.le_refl _
  | cons t ts ih =>
    rw [List.sum_cons,odds_add,Nat.pow_add,product,List.length_cons,Nat.pow_succ']
    apply Nat.le_trans (Nat.mul_le_mul (charge x t) (ih (run x t)))
    exact Nat.le_of_eq (by ac_rfl)

/-- Every nonrepeating orbit has a suffix where every partition of
every nonempty prefix costs at least 2^time / 3^number-of-blocks. -/
theorem obstruction (x : Nat) (esc : Escapes x) :
    ∃ i, ∀ ts : List Nat, 0<ts.sum →
      2^ts.sum < 3^ts.length * product (run x i) ts := by
  obtain ⟨i,h⟩ := expanding_suffix x esc
  exact ⟨i,fun ts p => Nat.lt_of_lt_of_le (h _ p) (lower _ _)⟩

/-- Even counting each prime of the offset only once cannot save a
fixed fraction of the bit length under abc. R can be the radical. -/
theorem radical {q B x t R j : Nat} (abc : Diophantine.ABC q B)
    (px : 0<x) (pR : 0<R) (odd : 0<odds x t) (supp : offset x t ∣ R^j) :
    (2^t)^(q+1) ≤ B*(6*x*R)^(q+1)*(3^t*(x+1)) := by
  let C := offset x t
  let g := x.gcd C
  let u := x/g
  let v := C/g
  let A := 3^odds x t*u
  have pg : 0<g := Nat.gcd_pos_of_pos_left C px
  have ex : g*u=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x C)
  have ec : g*v=C := Nat.mul_div_cancel' (Nat.gcd_dvd_right x C)
  have eq : g*(A+v)=2^t*run x t := by
    unfold A
    rw [Nat.mul_add,Nat.mul_left_comm,ex,ec,identity]
  have pc : C%3 ≠ 0 := by have := unit x t; unfold C; omega
  have pv : 0<v := Nat.pos_of_mul_pos_left (show 0<g*v by rw [ec]; omega)
  have pu : 0<u := Nat.pos_of_mul_pos_left (show 0<g*u by rwa [ex])
  have cop : A.Coprime v := by
    have m : v%3 ≠ 0 := by
      intro r
      apply pc
      rw [← ec,Nat.mul_mod,r,Nat.mul_zero,Nat.zero_mod]
    exact ((Progressions.unit3 m).symm.pow_left _).mul_left (Nat.coprime_div_gcd_div_gcd pg)
  let k := odds x t+t+j+1
  have p1 (z n w : Nat) (l : n ≤ k) : z^n*w ∣ (z*w)^k := by
    rw [Nat.mul_pow]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ l)
      (by simpa using Nat.pow_dvd_pow w (show 1≤k by unfold k; omega))
  have da : A ∣ (3*u)^k := p1 _ _ _ (by unfold k; omega)
  have dv : v ∣ R^k := Nat.dvd_trans (show v ∣ C by rw [← ec]; exact Nat.dvd_mul_left ..)
    (Nat.dvd_trans supp (Nat.pow_dvd_pow _ (by unfold k; omega)))
  have ds : A+v ∣ (2*run x t)^k := Nat.dvd_trans
    (show A+v ∣ 2^t*run x t by rw [← eq]; exact Nat.dvd_mul_left ..) (p1 _ _ _ (by unfold k; omega))
  have h := Nat.mul_dvd_mul (Nat.mul_dvd_mul da dv) ds
  rw [← Nat.mul_pow,← Nat.mul_pow] at h
  have b := abc _ _ _ _ (Nat.mul_pos (Nat.pow_pos (by decide)) pu) pv
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) pu) pR) (Nat.mul_pos (by decide) (run_pos x t px))) cop h
  have c := Nat.mul_le_mul (Nat.pow_le_pow_right pg (by omega : q≤q+1)) b
  rw [← Nat.mul_pow,eq,Nat.mul_left_comm _ B,← Nat.mul_pow,
    show g*(3*u*R*(2*run x t))=6*x*R*run x t by
      conv => rhs; lhs; lhs; rhs; rw [← ex]
      rw [show (6:Nat)=3*2 by decide]; ac_rfl] at c
  have f := Nat.mul_le_mul_right (2^t*run x t) c
  rw [← Nat.pow_succ,Nat.mul_pow,Nat.mul_pow (6*x*R),← Nat.mul_assoc B,
    Nat.mul_right_comm _ ((run x t)^(q+1))] at f
  have m := Nat.le_of_mul_le_mul_right f (Nat.pow_pos (run_pos x t px))
  exact Nat.le_trans m (Nat.mul_le_mul_left _ (Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Sparse.growth x t)))

end Collatz.Grouping
