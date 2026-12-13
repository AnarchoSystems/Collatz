import obstructions.ternary.Spacing

namespace Collatz.Maximal

/-- On every escape there are syndetically many near approaches that
cannot supply a shortcut, even if all the meeting data may be changed. -/
theorem missed (A H : Nat) :
    ∃ L, ∀ w, Escapes w → ∃ B, ∀ N≥B,
      ∃ D, N≤D ∧ D≤N+L ∧ Near w A D ∧ ¬ Success H D := by
  obtain ⟨W,h⟩ := syndetic A
  let L := seeds H*(W+1)+W
  obtain ⟨B,g⟩ := window H L
  refine ⟨L,fun w esc => ?_⟩
  obtain ⟨C,p⟩ := h w esc
  refine ⟨B+C,fun N high => ?_⟩
  have q (i : Nat) := p (N+i*(W+1)) (by omega)
  let f (i : Nat) := Classical.choose (q i)
  have s (i : Nat) : N+i*(W+1)≤f i ∧ f i≤N+i*(W+1)+W ∧ Near w A (f i) :=
    Classical.choose_spec (q i)
  apply Classical.byContradiction
  intro no
  have good (i : Nat) (u : i≤seeds H) : N≤f i ∧ f i≤N+L ∧ Success H (f i) := by
    obtain ⟨a,b,c⟩ := s i
    have := Nat.mul_le_mul_right (W+1) u
    unfold L
    refine ⟨by omega,by omega,Classical.byContradiction (fun fail => ?_)⟩
    exact no ⟨f i,by omega,by unfold L; omega,c,fail⟩
  obtain ⟨i,j,l,_,e⟩ := g N (by omega) f good
  have v := Nat.mul_le_mul_right (W+1) (show i+1≤j from l)
  rw [Nat.succ_mul] at v
  have := (s i).2.1
  have := (s j).1
  omega

end Collatz.Maximal
