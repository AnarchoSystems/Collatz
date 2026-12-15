import Collatz.Core

/-!
A code for late visits to a bounded interval. A point seen after
J steps need not itself be in the J-step image. Instead one can
record the last image point and the time left until the next one.
Note: Collatz/updates/late-targets.md.
-/
namespace Collatz.LateTargets

def Image (Y J a : Nat) : Prop :=
  ∃ x, x ≤ Y ∧ run x J = a

def Late (Y J a : Nat) : Prop :=
  a ≤ Y ∧ ∃ x t, x ≤ Y ∧ J ≤ t ∧ run x t = a

/-- The code (p,r) allows the zero-length visit at p itself. -/
def Code (Y J a p r : Nat) : Prop :=
  Image Y J p ∧ r ≤ J ∧ ∃ d,
    run p d = a ∧ (r = 0 → d = 0) ∧ Image Y J (run p (d+r)) ∧
    ∀ i, 0 < i → i < d+r → ¬ Image Y J (run p i)

private theorem before {Y J p : Nat} (hp : Image Y J p) (t : Nat) :
    ∃ b d, Image Y J b ∧ run b d = run p t ∧
      ∀ i, 0 < i → i ≤ d → ¬ Image Y J (run b i) := by
  induction t with
  | zero => exact ⟨p, 0, hp, rfl, by intros; omega⟩
  | succ t ih =>
    by_cases h : Image Y J (run p (t+1))
    · exact ⟨_, 0, h, rfl, by intros; omega⟩
    obtain ⟨b, d, hb, hd, hn⟩ := ih
    have e : run b (d+1) = run p (t+1) := by rw [run_add, hd, ← run_add]
    refine ⟨b, d+1, hb, e, ?_⟩
    intro i hi hl
    by_cases he : i = d+1
    · rwa [he, e]
    exact hn i hi (by omega)

private theorem first {Y J a : Nat} (t : Nat) (h : Image Y J (run a t)) :
    ∃ r, r ≤ t ∧ Image Y J (run a r) ∧ ∀ i, i < r → ¬ Image Y J (run a i) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases he : ∃ i, i < t ∧ Image Y J (run a i)
    · obtain ⟨i, hi, hh⟩ := he
      obtain ⟨r, hr, hm, hn⟩ := ih i hi hh
      exact ⟨r, by omega, hm, hn⟩
    exact ⟨t, Nat.le_refl _, h, fun i hi hh => he ⟨i, hi, hh⟩⟩

theorem encode {Y J a : Nat} (h : Late Y J a) : ∃ p r, Code Y J a p r := by
  obtain ⟨ha, x, t, hx, ht, rfl⟩ := h
  obtain ⟨b, d, hb, hd, hn⟩ := before (Y := Y) (J := J) (p := run x J)
    ⟨x, hx, rfl⟩ (t-J)
  rw [← run_add, Nat.add_sub_of_le ht] at hd
  obtain ⟨r, hr, hm, hf⟩ := first (Y := Y) (J := J) (a := run x t) J ⟨_, ha, rfl⟩
  refine ⟨b, r, hb, hr, d, hd, ?_, by rwa [run_add, hd], ?_⟩
  · intro hz
    subst r
    apply Classical.byContradiction
    intro hne
    exact hn d (by omega) (Nat.le_refl _) (by rw [hd]; exact hm)
  intro i hi hl
  by_cases hle : i ≤ d
  · exact hn i hi hle
  have e : run b i = run (run x t) (i-d) := by
    rw [← hd, ← run_add, Nat.add_sub_of_le (by omega : d ≤ i)]
  rw [e]
  exact hf _ (by omega)

theorem unique {Y J a b p r : Nat} (ha : Code Y J a p r)
    (hb : Code Y J b p r) : a = b := by
  obtain ⟨_, _, d, rfl, dh, h, hn⟩ := ha
  obtain ⟨_, _, e, rfl, eh, g, gn⟩ := hb
  by_cases hr : r = 0
  · rw [dh hr, eh hr]
  have : d = e := by
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact gn (d+r) (by omega) (by omega) h
    · exact hn (e+r) (by omega) (by omega) g
  rw [this]

end Collatz.LateTargets
