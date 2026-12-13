import Mathlib
import Collatz.Exclusive

namespace Collatz.Moving
open Finset

variable {B x c N R i j k : ℕ}

def selected (c x N : ℕ) := (range (N+1)).filter fun i => 0<kick c x i

def block (c x N i : ℕ) :=
  (value c x i).primeFactors.filter fun p =>
    ∀ j ∈ selected c x N, j≠i → ¬ p ∣ value c x j

def mass (c x N i : ℕ) := ∏ p ∈ block c x N i, p

private theorem mass_pos (c x N i : ℕ) : 0 < mass c x N i :=
  prod_pos fun _ h => (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1.pos

private theorem exhausted (px : 0<x) : ¬ Exclusive c x N (mass c x N i) i := by
  rintro ⟨p,hp,dv,miss,avoid⟩
  apply miss
  apply dvd_prod_of_mem (fun p : ℕ => p)
  apply mem_filter.mpr
  refine ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_def.mpr hp,dv,(value_pos c px i).ne'⟩,?_⟩
  intro j hj
  obtain ⟨a,b⟩ := mem_filter.mp hj
  exact avoid j (Nat.le_of_lt_succ (mem_range.mp a)) b

private theorem mostly_large (abc : Diophantine.ABC 1 B) (px : 0<x) (hc : c≤1)
    (high : exclusiveCost B N R < value c x 0) :
    (selected c x N).card ≤ ((selected c x N).filter (fun i => R < mass c x N i)).card + 1 := by
  let S := selected c x N
  let G := S.filter fun i => R < mass c x N i
  have wrong (i j : ℕ) (hi : i ∈ S \ G) (hj : j ∈ S \ G) (lt : i<j) : False := by
    obtain ⟨ai,bi⟩ := mem_sdiff.mp hi
    obtain ⟨aj,bj⟩ := mem_sdiff.mp hj
    have li := Nat.le_of_not_gt fun h => bi (mem_filter.mpr ⟨ai,h⟩)
    have lj := Nat.le_of_not_gt fun h => bj (mem_filter.mpr ⟨aj,h⟩)
    obtain ⟨a,pj⟩ := mem_filter.mp aj
    have f := exclusive_pair abc px hc lt (Nat.le_of_lt_succ (mem_range.mp a))
      (mem_filter.mp ai).2 pj (mass_pos c x N i) (mass_pos c x N j) li lj high
    exact f.elim (exhausted px) (exhausted px)
  have one : (S \ G).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    rcases lt_trichotomy i j with l|l|l
    · exact (wrong i j hi hj l).elim
    · exact l
    · exact (wrong j i hj hi l).elim
  have := card_sdiff_add_card_eq_card (show G ⊆ S from filter_subset ..)
  change S.card ≤ G.card+1
  omega

/-- Simultaneous cardinality and product bounds for every set of primes
covering the selected values. -/
theorem pool_size (abc : Diophantine.ABC 1 B) (px : 0<x) (hc : c≤1) (pr : 0<R)
    (high : exclusiveCost B N R < value c x 0)
    (S : Finset ℕ) (ps : ∀ p ∈ S, Nat.Prime p)
    (cov : ∀ i≤N, (value c x i).primeFactors ⊆ S) :
    (selected c x N).card ≤ S.card+1 ∧
    (R+1)^((selected c x N).card-1) ≤ ∏ p ∈ S, p := by
  let G := (selected c x N).filter (fun i => R < mass c x N i)
  have size : (selected c x N).card ≤ G.card+1 := mostly_large abc px hc high
  have sel (i) (hi : i ∈ G) : i ∈ selected c x N := (mem_filter.mp hi).1
  have dis : (↑G : Set ℕ).PairwiseDisjoint (block c x N) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro p a b
    exact (mem_filter.mp a).2 j (sel j hj) (Ne.symm ne)
      (Nat.mem_primeFactors.mp (mem_filter.mp b).1).2.1
  have sub : G.biUnion (block c x N) ⊆ S := by
    intro p hp
    obtain ⟨i,hi,bi⟩ := mem_biUnion.mp hp
    exact cov i (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (sel i hi)).1))
      (mem_filter.mp bi).1
  constructor
  · have card : G.card ≤ (G.biUnion (block c x N)).card := by
      rw [card_biUnion dis]
      calc
        _ = ∑ _i ∈ G, 1 := by simp
        _ ≤ _ := by
          apply sum_le_sum
          intro i hi
          have large : R < mass c x N i := (mem_filter.mp hi).2
          by_contra! h
          have e : block c x N i = ∅ := card_eq_zero.mp (by omega)
          simp [mass,e] at large
          omega
    exact size.trans (Nat.add_le_add_right (card.trans (card_le_card sub)) _)
  · calc
      _ ≤ (R+1)^G.card := Nat.pow_le_pow_right (by omega) (by omega)
      _ = ∏ _i ∈ G, (R+1) := (prod_const _).symm
      _ ≤ ∏ i ∈ G, mass c x N i := prod_le_prod fun i hi => (mem_filter.mp hi).2
      _ = ∏ p ∈ G.biUnion (block c x N), p := (prod_biUnion dis).symm
      _ ≤ _ := prod_le_prod_of_subset_of_one_le sub fun p hp _ => (ps p hp).pos

def lap (c x k : ℕ) := (range k).biUnion fun i => (value c x i).primeFactors

theorem lap_size (abc : Diophantine.ABC 1 B) (px : 0<x) (hc : c≤1) (pr : 0<R)
    (pk : 0<k) (cycle : run x k=x) (high : exclusiveCost B N R < value c x 0) :
    (selected c x N).card ≤ (lap c x k).card+1 ∧
    (R+1)^((selected c x N).card-1) ≤ ∏ p ∈ lap c x k, p := by
  apply pool_size abc px hc pr high
  · intro p hp
    obtain ⟨_,_,a⟩ := mem_biUnion.mp hp
    exact (Nat.mem_primeFactors.mp a).1
  · intro i _ p hp
    have e : run x i = run x (i%k) := by
      conv => lhs; arg 2; rw [← Nat.mod_add_div i k, Nat.add_comm]
      rw [run_add, run_cycle x k _ cycle]
    apply mem_biUnion.mpr
    refine ⟨i%k,mem_range.mpr (Nat.mod_lt i pk),?_⟩
    unfold value at hp ⊢
    rwa [e] at hp

private theorem odd_card (x n : ℕ) :
    ((range n).filter (fun i => 0<kick 0 x i)).card = odds x n := by
  induction n with
  | zero => simp [odds]
  | succ n ih =>
    rw [range_add_one,filter_insert,odds_add]
    by_cases o : run x n%2=0
    · simp [kick,o,odds] at ih ⊢
      exact ih
    · have a : n ∉ (range n).filter (fun i => 0<kick 0 x i) := by simp
      rw [ite_eq_left (by simp [kick,o]),card_insert_of_notMem a,ih]
      simp [odds,show run x n%2=1 by omega]

private theorem cost_steps (px : 0<x) (n : ℕ) :
    2^n*run x n ≤ 2^(2*odds x n)*x := by
  induction n generalizing x with
  | zero => simp [run,odds]
  | succ n ih =>
    rw [run,odds,Nat.mul_add,pow_add,pow_succ,mul_assoc]
    have a : 2*step x ≤ 2^(2*(x%2))*x := by
      unfold step
      split
      · rename_i e; rw [e]; simp; omega
      · rw [show x%2=1 by omega]; norm_num; omega
    calc
      _ = 2*(2^n*run (step x) n) := by ring
      _ ≤ 2*(2^(2*odds (step x) n)*step x) :=
        Nat.mul_le_mul_left _ (ih (step_pos x px))
      _ = 2^(2*odds (step x) n)*(2*step x) := by ring
      _ ≤ _ := by
        rw [pow_add,mul_comm (2^(2*(x%2))),mul_assoc]
        exact Nat.mul_le_mul_left _ a

/-- Either a full lap or the initial 2n+2 states suffice. Only
non-descent at the endpoint is used. -/
theorem minimum_support {n : ℕ} (abc : Diophantine.ABC 1 B) (px : 0<x) (pr : 0<R)
    (pk : 0<k) (span : run x k=x ∨ 2*n+2≤k) (minimum : x≤run x (2*n+2))
    (high : exclusiveCost B (2*n+1) R < x) :
    n ≤ (lap 0 x k).card ∧ (R+1)^n ≤ ∏ p ∈ lap 0 x k, p := by
  have large : exclusiveCost B (2*n+1) R < value 0 x 0 := by simpa [value,run]
  have h : (selected 0 x (2*n+1)).card ≤ (lap 0 x k).card+1 ∧
      (R+1)^((selected 0 x (2*n+1)).card-1) ≤ ∏ p ∈ lap 0 x k, p := by
    rcases span with cycle|len
    · exact lap_size abc px (by decide) pr pk cycle large
    apply pool_size abc px (by decide) pr large
    · intro p hp
      obtain ⟨_,_,a⟩ := mem_biUnion.mp hp
      exact (Nat.mem_primeFactors.mp a).1
    · intro i hi p hp
      exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),hp⟩
  rw [selected,odd_card] at h
  have lower : 2*n+1+1 ≤ 2*odds x (2*n+1+1) := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ minimum).trans
      (cost_steps px _)) px
  exact ⟨by omega,(Nat.pow_le_pow_right (by omega) (by omega)).trans h.2⟩

theorem shifted_lap (abc : Diophantine.ABC 1 B) (px : 0<x) (pr : 0<R)
    (pk : 0<k) (cycle : run x k=x) (high : exclusiveCost B N R < 2*x+1) :
    N ≤ (lap 1 x k).card ∧ (R+1)^N ≤ ∏ p ∈ lap 1 x k, p := by
  have h := lap_size abc px (by decide : 1≤1) pr pk cycle
    (show exclusiveCost B N R < value 1 x 0 from high)
  simpa [selected,kick] using h

/-- Arbitrarily late short windows with large prime supply on escape. -/
theorem escape_supply (abc : Diophantine.ABC 1 B) (esc : Escapes x)
    (n R L : ℕ) (pr : 0<R) :
    ∃ t≥L, n ≤ (lap 0 (run x t) (2*n+2)).card ∧
      (R+1)^n ≤ ∏ p ∈ lap 0 (run x t) (2*n+2), p := by
  classical
  obtain ⟨T,ht⟩ := esc.eventually (exclusiveCost B (2*n+1) R + 1)
  have ex : ∃ y, ∃ t≥max T L, run x t=y := ⟨_,max T L,le_rfl,rfl⟩
  obtain ⟨t,lt,e⟩ := Nat.find_spec ex
  have high := ht t (by omega)
  refine ⟨t,by omega,minimum_support abc (by omega) pr (by omega) (Or.inr le_rfl) ?_ high⟩
  rw [← run_add, e]
  exact Nat.find_min' ex ⟨_,by omega,rfl⟩

end Collatz.Moving
