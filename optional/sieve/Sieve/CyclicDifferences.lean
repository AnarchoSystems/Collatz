import Mathlib

namespace Collatz.CyclicDifferences
open Finset Pointwise

variable {m : ℕ}

/-- S is a nonempty level of hits. R covers all its nonzero differences
up to sign. It may be chosen inside a half set of representatives. -/
theorem one_level (prime : Nat.Prime m) (S R : Finset (ZMod m))
    (active : S.Nonempty)
    (apart : ∀ y ∈ S, y+1 ∈ S → False)
    (cover : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x-y ∈ R ∨ y-x ∈ R) :
    S.card - 1 ≤ R.card := by
  let inst : NeZero m := ⟨prime.ne_zero⟩
  let B := S.image (fun z => 0-z)
  have size : B.card = S.card := by
    apply card_image_of_injective
    intro x y he
    have hh := congrArg (fun z : ZMod m => 0-z) he
    simpa using hh
  have lower : min m (S.card+B.card-1) ≤ (S+B).card :=
    ZMod.cauchy_davenport prime active (active.image _)
  rw [size] at lower
  have missing : ¬ (1 : ZMod m) ∈ S+B := by
    intro h
    obtain ⟨x,hx,b,hb,eq⟩ := Finset.mem_add.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    have same : y+1 = x := by rw [← eq]; ring
    exact apart y hy (by rw [same]; exact hx)
  have small : (S+B).card < m := by
    have h := Finset.card_le_univ (insert (1 : ZMod m) (S+B))
    rw [card_insert_of_notMem missing,ZMod.card] at h
    omega
  -- In this Mathlib revision finite-set union is Max.max.
  let T := R.image (fun z => 0-z)
  have sub : S+B ⊆ insert 0 (Max.max R T) := by
    intro w hw
    obtain ⟨x,hx,b,hb,rfl⟩ := Finset.mem_add.mp hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    by_cases h : x = y
    · exact mem_insert.mpr (Or.inl (by rw [h]; ring))
    apply mem_insert.mpr
    apply Or.inr
    apply mem_union.mpr
    rcases cover x hx y hy h with hxy|hyx
    · exact Or.inl (by rw [show x+(0-y) = x-y by ring]; exact hxy)
    · exact Or.inr (mem_image.mpr ⟨y-x,hyx,by ring⟩)
  have upper := card_le_card sub
  have ins := card_insert_le (0 : ZMod m) (Max.max R T)
  have both := card_union_le R T
  have neg : T.card ≤ R.card := card_image_le
  omega

/-- At each gap the number of usable layers is bounded by its valuation. -/
theorem capacity (E v : ℕ) :
    (∑ e ∈ range E, min 1 (v-e)) ≤ v := by
  have exact_count : (∑ e ∈ range E, min 1 (v-e)) = min E v := by
    induction E with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,ih]
      omega
  omega

/-- Level e denotes the power p^(e+1). The two capacities at each
representative are the valuations for the two directions of that gap. -/
theorem half_bound (prime : Nat.Prime m) (E : ℕ) (S R : ℕ → Finset (ZMod m))
    (G : Finset (ZMod m)) (f g : ZMod m → ℕ)
    (active : ∀ e < E, (S e).Nonempty)
    (apart : ∀ e < E, ∀ y ∈ S e, y+1 ∈ S e → False)
    (cover : ∀ e < E, ∀ x ∈ S e, ∀ y ∈ S e, x ≠ y → x-y ∈ R e ∨ y-x ∈ R e)
    (inside : ∀ e < E, R e ⊆ G)
    (paid : ∀ e < E, ∀ d ∈ R e, e < f d ∧ e < g d) :
    (∑ e ∈ range E, ((S e).card-1)) ≤ ∑ d ∈ G, min (f d) (g d) := by
  calc
    _ ≤ ∑ e ∈ range E, ∑ d ∈ G, min 1 (min (f d) (g d)-e) := by
      apply sum_le_sum
      intro e he
      have h := mem_range.mp he
      apply le_trans (one_level prime (S e) (R e) (active e h) (apart e h) (cover e h))
      have count : (R e).card = ∑ d ∈ R e, min 1 (min (f d) (g d)-e) := by
        have eq : (∑ d ∈ R e, min 1 (min (f d) (g d)-e)) = ∑ d ∈ R e, (1 : ℕ) := by
          apply sum_congr rfl
          intro d hd
          have hp := paid e h d hd
          omega
        rw [eq]
        simp
      rw [count]
      exact sum_le_sum_of_subset_of_nonneg (inside e h) (fun _ _ _ => Nat.zero_le _)
    _ = ∑ d ∈ G, ∑ e ∈ range E, min 1 (min (f d) (g d)-e) := sum_comm
    _ ≤ _ := sum_le_sum (fun d hd => capacity E (min (f d) (g d)))

theorem squared_bound (G : Finset (ZMod m)) (f g : ZMod m → ℕ) (v : ℕ)
    (half : v ≤ ∑ d ∈ G, min (f d) (g d)) :
    2*v ≤ ∑ d ∈ G, (f d + g d) := by
  apply le_trans (Nat.mul_le_mul_left 2 half)
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  omega

end Collatz.CyclicDifferences
