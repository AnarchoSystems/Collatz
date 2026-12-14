import Mathlib

/-! The disjoint-support graph for three available odd primes. -/
namespace Collatz.SupportWords

/-- Vertices are encoded by their nonempty bit masks:
`1,2,4` are singletons, `3,5,6` are doubletons and `7` is the full set. -/
def vertex (u : Fin 7) : ℕ := u.val + 1

/-- Disjointness table for the seven nonempty subsets of three primes. -/
def adjacent (u v : Fin 7) : Prop :=
  match vertex u, vertex v with
  | 1, 2 => True
  | 1, 4 => True
  | 1, 6 => True
  | 2, 1 => True
  | 2, 4 => True
  | 2, 5 => True
  | 3, 4 => True
  | 4, 1 => True
  | 4, 2 => True
  | 4, 3 => True
  | 5, 2 => True
  | 6, 1 => True
  | _, _ => False

def singleton (u : Fin 7) : Prop := vertex u = 1 ∨ vertex u = 2 ∨ vertex u = 4

def doubleton (u : Fin 7) : Prop := vertex u = 3 ∨ vertex u = 5 ∨ vertex u = 6

/-- The table really is an undirected graph. -/
theorem adjacent_symm : ∀ u v : Fin 7, adjacent u v ↔ adjacent v u := by
  decide

/-- The vertex containing all three primes has no possible neighbour. -/
theorem full_support_isolated : ∀ u : Fin 7, vertex u = 7 → ∀ v : Fin 7, ¬ adjacent u v := by
  decide

/-- Every doubleton is a leaf.  Thus a walk entering one must immediately
return to the singleton from which it entered. -/
theorem through_doubleton_backtracks :
    ∀ u v w : Fin 7, adjacent u v → doubleton v → adjacent v w → u = w := by
  decide

/-- Three pairwise-disjoint nonempty supports chosen from three primes are
exactly the three singleton vertices.  These are precisely the length-two
walks for which the endpoint prime is not reused. -/
theorem nonreuse_is_singleton_triangle :
    ∀ u v w : Fin 7, adjacent u v → adjacent v w → adjacent u w →
      singleton u ∧ singleton v ∧ singleton w := by
  decide

/-- On the singleton core, adjacency means that the two vertices differ. -/
theorem singleton_core_is_triangle :
    ∀ u v : Fin 7, singleton u → singleton v → (adjacent u v ↔ u ≠ v) := by
  decide

variable {a b c x y z : ℕ}

/-- The elementary product window for three nontrivial ordinary odd phases
forces total exponent five.  The bounds are the integer form of
`3^3 < 2^E` and `5^3 * 2^E ≤ 16^3`. -/
theorem three_phase_exponent_sum (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (growth : 27 < 2^(a+b+c)) (bound : 125*2^(a+b+c) ≤ 4096) :
    a+b+c = 5 := by
  have lower : 5 ≤ a+b+c := by
    by_cases h : 5 ≤ a+b+c
    · exact h
    have pow : 2^(a+b+c) ≤ 2^4 := Nat.pow_le_pow_right (by decide) (by omega)
    have sixteen : 2^(a+b+c) ≤ 16 := by simpa using pow
    omega
  have upper : a+b+c < 6 := by
    by_cases h : a+b+c < 6
    · exact h
    have pow : 2^6 ≤ 2^(a+b+c) := Nat.pow_le_pow_right (by decide) (by omega)
    have lower_product : 8000 ≤ 125*2^(a+b+c) := by
      have scaled := Nat.mul_le_mul_left 125 pow
      simpa using scaled
    omega
  omega

/-- There is no nontrivial ordinary cycle with exactly three odd phases.
Once the exponent total is five, the six positive compositions give six
inconsistent linear systems. -/
theorem no_three_odd_phase_cycle (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (growth : 27 < 2^(a+b+c)) (bound : 125*2^(a+b+c) ≤ 4096)
    (first : 2^a*y = 3*x+1) (second : 2^b*z = 3*y+1)
    (third : 2^c*x = 3*z+1) : False := by
  have total := three_phase_exponent_sum ha hb hc growth bound
  have cases :
      (a = 1 ∧ b = 1 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 2) ∨
      (a = 1 ∧ b = 3 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 2) ∨
      (a = 2 ∧ b = 2 ∧ c = 1) ∨ (a = 3 ∧ b = 1 ∧ c = 1) := by
    omega
  rcases cases with h|h|h|h|h|h
  · rcases h with ⟨rfl,rfl,rfl⟩
    simp at first second third
    omega
  · rcases h with ⟨rfl,rfl,rfl⟩
    simp at first second third
    omega
  · rcases h with ⟨rfl,rfl,rfl⟩
    simp at first second third
    omega
  · rcases h with ⟨rfl,rfl,rfl⟩
    simp at first second third
    omega
  · rcases h with ⟨rfl,rfl,rfl⟩
    simp at first second third
    omega
  · rcases h with ⟨rfl,rfl,rfl⟩
    simp at first second third
    omega

end Collatz.SupportWords
