import Collatz.Family

/-! The large-prime estimate in A5.md. Bits are listed in increasing
order of their pair index. -/
namespace Collatz.PairSums
open Progressions

def value : List Bool → Nat
  | [] => 0
  | b::w => b.toNat*3^w.length + 4*value w

theorem bound (w : List Bool) :
    value w + 3^w.length ≤ 4^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [value,List.length_cons,Nat.pow_succ,Nat.pow_succ]
    cases b <;> simp only [Bool.toNat_true,Bool.toNat_false,Nat.zero_mul,Nat.one_mul] <;> omega

theorem unique {v w : List Bool} (len : v.length=w.length)
    (e : value v=value w) : v=w := by
  induction v generalizing w with
  | nil => cases w <;> simp_all
  | cons b v ih =>
    cases w with
    | nil => simp at len
    | cons c w =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [value,value,len] at e
      have := odd_pow w.length
      have h : b=c := by
        cases b <;> cases c <;> simp at e ⊢ <;> omega
      subst c
      rw [ih len (by omega)]

/-- After fixing the other bits, any given residue selects at most
one assignment to l free pairs when 4^l ≤ p. -/
theorem one_assignment {p A U : Nat} {v w : List Bool}
    (unit : p.Coprime U) (len : v.length=w.length) (size : 4^v.length ≤ p)
    (e : EqMod p (U*value v+A) (U*value w+A)) : v=w := by
  have h := e.cancelAdd.cancelMul unit
  have s (z : List Bool) (l : z.length=v.length) : value z < p := by
    have := bound z
    have : 0<3^z.length := Nat.pow_pos (by decide)
    rw [← l] at size
    omega
  unfold EqMod at h
  rw [Nat.mod_eq_of_lt (s v rfl),Nat.mod_eq_of_lt (s w len.symm)] at h
  exact unique len h

open Family

def pairs : List Bool → List Bool
  | [] => []
  | b::w => (!b)::b::pairs w

theorem weight (w : List Bool) : count (pairs w)=w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [pairs,count,ih,Nat.add_comm]

/-- Every variable pair contributes its base coefficient, and moving
the odd bit one place later adds that same coefficient once more. -/
theorem correction_pairs (w : List Bool) :
    Family.correction (pairs w)+3^w.length = 4^w.length+value w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [pairs,Family.correction,Family.correction,count,weight,List.length_cons,value,
      Nat.pow_succ,Nat.pow_succ,Nat.pow_add]
    cases b <;> simp <;> omega

/-- Two consecutive small centered residues force exact growth. -/
theorem small_step {x y m : Int} (xp : 8*x < m) (xn : -m < 8*x)
    (yp : 8*y < m) (yn : -m < 8*y)
    (h : m ∣ 3*y-4*x) : 3*y=4*x := by
  obtain ⟨k,e⟩ := h
  rcases Int.lt_trichotomy k 0 with l|l|l
  · have := Int.mul_le_mul_of_nonneg_left (show k≤ -1 by omega) (show 0≤m by omega)
    omega
  · rw [l] at e; omega
  have := Int.mul_le_mul_of_nonneg_left (show 1≤k by omega) (show 0≤m by omega)
  omega

/-- If all residues through index n stay small, the last residue
has grown by the exact ratio (4/3)^n. -/
theorem block {m : Int} (r : Nat → Int) (n : Nat)
    (small : ∀ i≤n, -m < 8*r i ∧ 8*r i < m)
    (recurrence : ∀ i<n, m ∣ 3*r (i+1)-4*r i) :
    3^n*r n=4^n*r 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have u := small n (by omega)
    have v := small (n+1) (by omega)
    have e := small_step u.2 u.1 v.2 v.1 (recurrence n (by omega))
    have f := ih (fun i l => small i (by omega)) (fun i l => recurrence i (by omega))
    rw [Int.pow_succ,Int.mul_assoc,e,Int.mul_left_comm, f,Int.pow_succ,Int.mul_comm _ 4,
      Int.mul_assoc]

end Collatz.PairSums
