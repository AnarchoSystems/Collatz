import Collatz.Invariants
import Collatz.NearBudget

namespace Collatz.Maximal
open Family Progressions

/-- At translation one no nonpositive integer can trace a word to
a positive endpoint. Here k is the magnitude of the putative start. -/
theorem no_cross (w : List Bool) (y k : Nat) (py : 0<y) :
    Family.correction w ≠ 2^w.length*y + 3^count w*k := by
  induction w generalizing k with
  | nil => simp [Family.correction]; omega
  | cons h w ih =>
    rw [Family.correction,List.length_cons,Nat.pow_succ',count,Nat.pow_add,
      Nat.mul_assoc 2, Nat.mul_comm (3^h.toNat),Nat.mul_assoc (3^count w)]
    intro e
    have d : 3^h.toNat*k % 2 = h.toNat := by
      have m := odd_pow (count w)
      have := congrArg (·%2) e
      rw [Nat.add_mod,Nat.add_mod (2*_), Nat.mul_mod (3^count w),m] at this
      cases h <;> simp at this ⊢ <;> omega
    let l := (3^h.toNat*k)/2
    have f : 3^h.toNat*k = 2*l+h.toNat := by unfold l; omega
    rw [f,Nat.mul_add (3^count w),Nat.mul_comm h.toNat,
        Nat.mul_left_comm (3^count w) 2] at e
    exact ih l (by omega)

/-- For positive endpoints congruence alone realizes a positive start.
No separate lower bound on the candidate start is needed. -/
theorem lift {y : Nat} (py : 0<y) (w : List Bool)
    (e : EqMod (3^count w) (2^w.length*y) (Family.correction w)) :
    ∃ x, 0<x ∧ trace 1 x w y := by
  have lt : Family.correction w < 2^w.length*y := by
    apply Nat.lt_of_not_ge
    intro h
    obtain ⟨k,g⟩ := (EqMod.diff h).mp e.symm
    exact no_cross w y k py (by omega)
  obtain ⟨k,g⟩ := (EqMod.diff (Nat.le_of_lt lt)).mp e
  exact ⟨k,Nat.pos_of_mul_pos_left (show 0<3^count w*k by omega),
    realize rfl _ _ _ (by rw [Nat.one_mul]; omega)⟩

/-- A least counterexample is minimal among positive ancestors of
every point on its orbit, including for unequal observation times. -/
def Minimal (x : Nat) :=
  ∀ t z s, 0<z → run z s=run x t → x≤z

theorem necessary {x : Nat} (bad : ¬ReachesOne x)
    (least : ∀ z, 0<z → z<x → ReachesOne z) : Minimal x := by
  intro t z s p e
  apply Nat.le_of_not_gt
  intro l
  exact bad (rewind _ t (e ▸ forward z s (least z p l)))

theorem cost {x : Nat} (px : 0<x) (m : Minimal x) (t : Nat) (v : List Bool)
    (e : EqMod (3^count v) (2^v.length*run x t) (Family.correction v)) :
    3^count v*x + Family.correction v ≤ 2^v.length*run x t := by
  obtain ⟨z,p,h⟩ := lift (run_pos x t px) v e
  have eq := affine_trace (b:=1) rfl v h
  have y := returns v h
  rw [NearBudget.one] at y
  rw [eq,Nat.one_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (m t z _ p y)) _

def MaximalWord (w : List Bool) :=
  ∀ v : List Bool, v.length=w.length → count v=count w →
    EqMod (3^count w) (Family.correction v) (Family.correction w) →
    Family.correction v ≤ Family.correction w

theorem maximal_prefix {x y : Nat} {w : List Bool} (px : 0<x) (m : Minimal x)
    (h : trace 1 x w y) : MaximalWord w := by
  intro v l c e
  have f := affine_trace (b:=1) rfl w h
  have r := returns w h
  rw [NearBudget.one] at r
  rw [Nat.one_mul] at f
  have p := cost px m w.length v (by
    rw [r,l,c,f]
    apply EqMod.trans _ e.symm
    rw [EqMod,Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right ..),Nat.zero_add,Nat.mod_mod])
  rw [r,l,c,f] at p
  omega

def failed := [true,true,true,false,false]

theorem violated : ¬ MaximalWord failed := by
  intro h
  have := h [false,true,true,false,true] rfl rfl (by unfold EqMod; decide)
  exact (by decide : ¬(Family.correction [false,true,true,false,true] ≤ Family.correction failed)) this

set_option maxRecDepth 4096 in
theorem factory_example : trace 2521 31 failed 1523 ∧
    runB 2521 31 50=31 ∧ Nat.Coprime 31 2521 ∧ 2521%2520=1 := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [failed,trace,stepB]
  · decide
  · decide
  · decide


private theorem pow_eq {x y : Nat} (e : EqMod 47 x y) (k : Nat) :
    EqMod 47 (x^k) (y^k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ,Nat.pow_succ]; exact ih.mul e

theorem label (x t : Nat) : (runB 47 x t)^23%47=x^23%47 := by
  obtain ⟨a,_,h⟩ := Invariants.class_run (b:=47) rfl x t
  have e := pow_eq h 23
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,
      Nat.mul_comm t,Nat.mul_comm a,Nat.pow_mul,Nat.pow_mul 3] at e
  have u := pow_eq (show EqMod 47 (2^23) 1 by rfl) t
  have v := pow_eq (show EqMod 47 (3^23) 1 by rfl) a
  simpa only [EqMod,Nat.one_pow,Nat.one_mul] using
    ((u.symm.mul (EqMod.refl _)).trans e).trans (v.mul (EqMod.refl _))

theorem minimal47 (t z s : Nat) (e : runB 47 z s=runB 47 5 t) : 5≤z := by
  have h := label z s
  rw [e,label] at h
  have small : ∀ i : Fin 5, (i.val^23)%47 ≠ 5^23%47 := by decide
  exact Nat.le_of_not_gt (fun l => small ⟨z,l⟩ h.symm)

def word47 := [true,true,false,true,false,false,true,false,false]

set_option maxRecDepth 4096 in
theorem separator : runB 47 5 18=5 ∧ Nat.Coprime 5 47 ∧
    47<2^18-3^7 ∧ trace 47 5 word47 13 ∧ ¬MaximalWord word47 := by
  refine ⟨by decide,by decide,by decide,by simp [word47,trace,stepB],?_⟩
  intro h
  let v := [true,false,false,false,true,false,true,false,true]
  have e := h v rfl rfl (by unfold EqMod; decide +revert)
  exact (by decide : ¬(Family.correction [true,false,false,false,true,false,true,false,true]
    ≤ Family.correction word47)) e

end Collatz.Maximal
