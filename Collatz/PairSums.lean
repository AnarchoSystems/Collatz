import Collatz.Pump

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

/-- The A5 word: prefix, n variable pairs, o ones, z zeros. Its weight
does not depend on the pair choices. -/
def word (p w : List Bool) (o z : Nat) :=
  p ++ pairs w ++ List.replicate o true ++ List.replicate z false

theorem word_count (p w : List Bool) (o z : Nat) :
    count (word p w o z) = count p+w.length+o := by
  unfold word
  rw [(zeros z _).1,pad,Pump.count_append,weight]

theorem word_length (p w : List Bool) (o z : Nat) :
    (word p w o z).length = p.length+2*w.length+o+z := by
  have l (w : List Bool) : (pairs w).length = 2*w.length := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [pairs,ih]; omega
  simp [word,l]; omega

/-- Section 2 of A5.md: the correction is affine in the pair choices with
unit coefficient U = 2^|p| 3^o, the offset A independent of the choices. -/
theorem word_correction (p : List Bool) (o z : Nat) (w : List Bool) :
    Family.correction (word p w o z) =
      2^p.length*3^o*value w + Family.correction (word p (List.replicate w.length false) o z) := by
  have key (w : List Bool) : Family.correction (word p w o z)+2^p.length*3^o*3^w.length =
      3^(w.length+o)*Family.correction p + 2^p.length*(3^o*4^w.length +
        2^(2*w.length)*Family.correction (List.replicate o true)) + 2^p.length*3^o*value w := by
    have l : (pairs w).length = 2*w.length := by
      induction w with
      | nil => rfl
      | cons b w ih => simp [pairs,ih]; omega
    have ones : count (List.replicate o true) = o := by
      have := pad [] o; simpa [count] using this
    have c := correction_pairs w
    unfold word
    rw [(zeros z _).2,Pump.correction_append,Pump.correction_append,ones,weight,
      List.length_append,l,Nat.pow_add,Nat.pow_add,Nat.pow_mul]
    have : (2:Nat)^2 = 4 := rfl
    rw [this]
    grind
  have v0 : value (List.replicate w.length false) = 0 := by
    generalize w.length = n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,value,ih]
  have k0 := key (List.replicate w.length false)
  rw [List.length_replicate,v0,Nat.mul_zero,Nat.add_zero] at k0
  have k1 := key w
  omega

/-- The pair coefficients U 4^i 3^(n-1-i) progress by exactly 4/3. -/
theorem coefficients (U n i : Nat) (l : i+1<n) :
    3*(U*4^(i+1)*3^(n-1-(i+1))) = 4*(U*4^i*3^(n-1-i)) := by
  rw [show n-1-i = (n-1-(i+1))+1 by omega,Nat.pow_succ,Nat.pow_succ]; grind

end Collatz.PairSums
