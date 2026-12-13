import Collatz.Exclusion

/-! C2 of Collatz/QUEUE.md, archived: rotating a common part into a prefix
makes C1 equivalent to the prefix congruence. -/
namespace Collatz.Exclusion
open Progressions Family Pump

/-- Two returns whose words share the prefix p and differ in blocks of
equal length and weight: D(x − x') = 2^|p| b (C_u − C_u'). -/
theorem prefix_identity {b x x' D : Nat} (o : b%2=1) (p u u' : List Bool)
    (len : u.length=u'.length) (cnt : count u=count u')
    (e : 2^(p++u).length = 3^count (p++u)+D)
    (h : trace b x (p++u) x) (h' : trace b x' (p++u') x') :
    (D:Int)*(x-x') = 2^p.length*b*(Family.correction u-Family.correction u') := by
  have a := affine_trace o _ h
  have a' := affine_trace o _ h'
  have l' : (p++u').length = (p++u).length := by simp [len]
  have c' : count (p++u') = count (p++u) := by simp [count_append,cnt]
  rw [l',c',e,Nat.add_mul] at a'
  rw [e,Nat.add_mul] at a
  have r : D*x = b*Family.correction (p++u) := by omega
  have r' : D*x' = b*Family.correction (p++u') := by omega
  rw [correction_append] at r r'
  rw [← cnt] at r'
  have ri : (D:Int)*x = b*(3^count u*Family.correction p + 2^p.length*Family.correction u) := by
    exact_mod_cast r
  have ri' : (D:Int)*x' = b*(3^count u*Family.correction p + 2^p.length*Family.correction u') := by
    exact_mod_cast r'
  rw [Int.mul_sub, ri, ri']
  push_cast
  simp only [Int.mul_add, Int.mul_sub]
  ac_nf
  omega

/-- **C2.** For odd D, C1's divisibility after rotating the common part
into a prefix is equivalent to the congruence x ≡ x' mod 2^|p| that equal
parity prefixes give directly. So C1 adds no arithmetic beyond the
prefix congruence. Only the sizes of the block corrections can add
anything. -/
theorem prefix_equiv {b x x' D : Nat} (o : b%2=1) (p u u' : List Bool)
    (len : u.length=u'.length) (cnt : count u=count u') (cd : D.Coprime 2)
    (e : 2^(p++u).length = 3^count (p++u)+D)
    (h : trace b x (p++u) x) (h' : trace b x' (p++u') x') :
    (2:Int)^p.length ∣ (x:Int)-x' ↔
      (D:Int) ∣ b*(Family.correction u-Family.correction u') := by
  have id := prefix_identity o p u u' len cnt e h h'
  have D0 : (D:Int) ≠ 0 := by
    intro z; have : D = 0 := by exact_mod_cast z
    subst this; simp at cd
  have P0 : (2:Int)^p.length ≠ 0 := Int.pow_ne_zero (by decide)
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk, Int.mul_left_comm, Int.mul_assoc] at id
    exact (Int.eq_of_mul_eq_mul_left P0 id).symm
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [Int.mul_assoc, hk, Int.mul_left_comm] at id
    exact Int.eq_of_mul_eq_mul_left D0 id

end Collatz.Exclusion
