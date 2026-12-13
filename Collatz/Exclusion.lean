import Collatz.Invariants

/-! C1 of QUEUE.md. Two returns with the same translation whose words
differ only in one block of equal length and weight. -/
namespace Collatz.Exclusion
open Progressions Family Pump

theorem block (p u u' s : List Bool) (len : u.length=u'.length) (cnt : count u=count u') :
    Family.correction (p++u++s) + 3^count s*2^p.length*Family.correction u' =
      Family.correction (p++u'++s) + 3^count s*2^p.length*Family.correction u := by
  simp only [correction_append,List.length_append,cnt]
  grind

/-- The denominator, freed from its common factor with b, divides the
difference of the block corrections. -/
theorem divides {b x x' D : Nat} (o : b%2=1) (p u u' s : List Bool)
    (len : u.length=u'.length) (cnt : count u=count u')
    (cd : D.Coprime 6)
    (e : 2^(p++u++s).length = 3^count (p++u++s)+D)
    (h : trace b x (p++u++s) x) (h' : trace b x' (p++u'++s) x')
    (le : Family.correction u' ≤ Family.correction u) :
    D ∣ b*(Family.correction u-Family.correction u') := by
  have a := affine_trace o _ h
  have a' := affine_trace o _ h'
  have l' : (p++u'++s).length = (p++u++s).length := by simp [len]
  have c' : count (p++u'++s) = count (p++u++s) := by simp [count_append,cnt]
  rw [l',c',e,Nat.add_mul] at a'
  rw [e,Nat.add_mul] at a
  have r : D*x = b*Family.correction (p++u++s) := by omega
  have r' : D*x' = b*Family.correction (p++u'++s) := by omega
  have bl := block p u u' s len cnt
  let K := 3^count s*2^p.length
  have split : Family.correction (p++u++s) =
      Family.correction (p++u'++s) + K*(Family.correction u-Family.correction u') := by
    have : K*Family.correction u = K*Family.correction u' + K*(Family.correction u-Family.correction u') := by
      rw [← Nat.mul_add]; congr 1; omega
    unfold K at this ⊢; omega
  rw [split,Nat.mul_add,← r'] at r
  have xx : x' ≤ x := by
    apply Nat.le_of_not_gt; intro g
    have pd : 0 < D := by
      apply Nat.pos_of_ne_zero; intro z; rw [z] at cd; simp at cd
    have := Nat.mul_lt_mul_of_pos_left g pd
    omega
  have dv : D ∣ K*(b*(Family.correction u-Family.correction u')) := by
    refine ⟨x-x',?_⟩
    generalize Family.correction u - Family.correction u' = d at r ⊢
    rw [Nat.mul_sub D x x',Nat.mul_left_comm]; omega
  have cK : D.Coprime K := by
    have c2 : D.Coprime 2 := Nat.Coprime.coprime_dvd_right (by decide : 2∣6) cd
    have c3 : D.Coprime 3 := Nat.Coprime.coprime_dvd_right (by decide : 3∣6) cd
    exact Nat.Coprime.mul_right (c3.pow_right _) (c2.pow_right _)
  exact cK.dvd_of_dvd_mul_left dv

/-- An adjacent swap 10 ↔ 01 changes the block correction by one, so
the denominator divides b. For b = 1 only the trivial lap 4 − 3 remains. -/
theorem swap {b x x' : Nat} (o : b%2=1) (p s : List Bool)
    (D : Nat) (cd : D.Coprime 6)
    (e : 2^(p++[true,false]++s).length = 3^count (p++[true,false]++s)+D)
    (h : trace b x (p++[false,true]++s) x) (h' : trace b x' (p++[true,false]++s) x') :
    D ∣ b := by
  have := divides o p [false,true] [true,false] s rfl rfl cd
    (by have l : (p++[false,true]++s).length = (p++[true,false]++s).length := by simp
        have c : count (p++[false,true]++s) = count (p++[true,false]++s) := by
          simp [count_append,count]
        rw [l,c]; exact e) h h' (by decide)
  simpa [Family.correction,count] using this

theorem ordinary_swap {x x' : Nat} (p s : List Bool)
    (D : Nat) (cd : D.Coprime 6) (pa : 0 < count (p++[true,false]++s))
    (e : 2^(p++[true,false]++s).length = 3^count (p++[true,false]++s)+D)
    (h : trace 1 x (p++[false,true]++s) x) (h' : trace 1 x' (p++[true,false]++s) x') :
    (p++[true,false]++s).length = 2 ∧ count (p++[true,false]++s) = 1 := by
  have d := swap (by decide) p s D cd e h h'
  have : D = 1 := Nat.eq_one_of_dvd_one d
  subst this
  exact Invariants.unit_denominator pa e

end Collatz.Exclusion
