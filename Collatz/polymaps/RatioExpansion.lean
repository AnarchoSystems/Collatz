/-!
Scaled first- and second-order errors of a product of integer factors.
-/

namespace Collatz.Polymaps.RatioExpansion

def factors (y : Int) (xs : List Int) := (xs.map (y - ·)).prod

def first (y : Int) (xs : List Int) := y * (factors y xs - y ^ xs.length)

def second (y : Int) (xs : List Int) :=
  y * (first y xs + xs.sum * y ^ xs.length)

theorem first_cons (y u : Int) (xs : List Int) :
    first y (u::xs) = (y-u) * first y xs - u*y*y^xs.length := by
  simp only [first, factors, List.map_cons, List.prod_cons, List.length_cons, Int.pow_succ]
  grind

theorem second_cons (y u : Int) (xs : List Int) :
    second y (u::xs) = y * second y xs - u*y*first y xs := by
  simp only [second, first_cons, List.sum_cons, List.length_cons, Int.pow_succ]
  grind

theorem errors (y : Int) (xs : List Int) {M Z : Nat} (hz : Z ≤ y.natAbs)
    (hu : ∀ u ∈ xs, Int.natAbs u ≤ M*Z) :
    (first y xs).natAbs ≤ (1+2*M)^xs.length * Z * y.natAbs^xs.length ∧
    (second y xs).natAbs ≤ (1+2*M)^xs.length * Z^2 * y.natAbs^xs.length := by
  induction xs with
  | nil => simp [first, second, factors]
  | cons u xs ih =>
    obtain ⟨h1,h2⟩ := ih (fun v hv => hu v (List.mem_cons_of_mem u hv))
    have h := hu u (List.mem_cons_self ..)
    have hsub : (y-u).natAbs ≤ (1+M)*y.natAbs := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_trans (Int.natAbs_sub_le ..)
        (Nat.add_le_add_left (Nat.le_trans h (Nat.mul_le_mul_left M hz)) _)
    have hp : 1 ≤ (1+2*M)^xs.length := Nat.pow_pos (by omega)
    simp only [List.length_cons, Nat.pow_succ]
    constructor
    · rw [first_cons]
      apply Nat.le_trans (Int.natAbs_sub_le ..)
      simp only [Int.natAbs_mul, Int.natAbs_pow]
      apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul hsub h1)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)))
      calc
        _ ≤ (1+M)*y.natAbs*((1+2*M)^xs.length*Z*y.natAbs^xs.length) +
              M*Z*y.natAbs*y.natAbs^xs.length*(1+2*M)^xs.length :=
            Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hp) _
        _ = _ := by grind
    · rw [second_cons]
      apply Nat.le_trans (Int.natAbs_sub_le ..)
      simp only [Int.natAbs_mul]
      apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ h2)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ h) h1))
      have hc : 1+M ≤ 1+2*M := by omega
      apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ hc)))
      exact Nat.le_of_eq (by grind)

end Collatz.Polymaps.RatioExpansion
