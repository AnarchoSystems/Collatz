import Collatz.Factors

/-! A low return extends a collision-free initial string of parity blocks.
The starts are consecutive, so the estimate concerns the first repetition. -/

namespace Collatz.Factors

def InitialUnique (x k last : Nat) : Prop :=
  ∀ i j, i < j → j ≤ last → block (run x i) k ≠ block (run x j) k

theorem bridge {x t h a b : Nat} (esc : Escapes x)
    (low : x < 2^h) (ret : run x t < 2^h)
    (rate : 3^a ≤ 2^(a+b)) (join : t ≤ a+b+1) :
    InitialUnique x (h+b) (t+a) := by
  have bound : ∀ i ≤ t+a, run x i < 2^(h+b) := by
    intro i hi
    by_cases cut : i ≤ a
    · exact ahead low rate cut
    exact around ret rate (by omega) hi
  intro i j ij jt
  exact distinct (bound i (by omega)) (bound j jt) (esc i j ij)

/-- An early collision forces a whole interval above the height threshold. -/
theorem plateau {x h a b i j : Nat} (esc : Escapes x)
    (low : x < 2^h) (rate : 3^a ≤ 2^(a+b)) (ij : i < j)
    (matchWord : block (run x i) (h+b) = block (run x j) (h+b))
    {t : Nat} (left : j ≤ t+a) (right : t ≤ a+b+1) :
    2^h ≤ run x t := by
  exact Nat.le_of_not_gt fun ret => bridge esc low ret rate right i j ij left matchWord

theorem fastInitial {x : Nat} (esc : Escapes x) (K : Nat)
    (short : ∀ k ≥ K, ¬ InitialUnique x k (4*k)) :
    ∃ B, ∀ t ≥ B, 2^(t/27-6) ≤ run x t := by
  refine ⟨27*(x+K+8), fun t ht => ?_⟩
  let q := (t+26)/27
  have low : x < 2^(t/27-6) := Nat.lt_trans (by omega : x<t/27-6) Nat.lt_two_pow_self
  apply Nat.le_of_not_gt
  intro ret
  have h := bridge esc low ret (concrete q) (by unfold q; omega)
  apply short (t/27-6 + 10*q) (by omega)
  exact fun i j ij jt => h i j ij (by unfold q at *; omega)

end Collatz.Factors
