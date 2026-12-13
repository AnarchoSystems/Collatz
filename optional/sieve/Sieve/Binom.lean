import Sieve.Entropy

/-! The number of weight-a block classes is a binomial coefficient, giving
the explicit form of `entropy`. -/
namespace Collatz.SieveProof
open Finset Slots

lemma count_ofFn {c : ℕ} (f : Fin c → Bool) : Family.count (List.ofFn f) = ∑ j, (f j).toNat := by
  induction c with
  | zero => simp [Family.count]
  | succ c ih => rw [List.ofFn_succ, Fin.sum_univ_succ]; simp [Family.count, ih]

lemma ones_chunks {N c : ℕ} (χ : Fin N → Fin c → Bool) :
    ones (cls (chunks χ)) = N + ∑ i, ∑ j, (χ i j).toNat := by
  rw [ones_cls, chunks_length]
  congr 1
  simp only [chunks, List.map_ofFn]
  rw [List.sum_ofFn]
  simp [Function.comp, count_ofFn]

lemma card_weight (N c w : ℕ) :
    #{χ : Fin N → Fin c → Bool | ∑ i, ∑ j, (χ i j).toNat = w} = (N*c).choose w := by
  classical
  have key : #{χ : Fin N → Fin c → Bool | ∑ i, ∑ j, (χ i j).toNat = w} =
      #(powersetCard w (univ : Finset (Fin N × Fin c))) := by
    apply Finset.card_bij (fun χ _ => univ.filter (fun ij : Fin N × Fin c => χ ij.1 ij.2))
    · intro χ hχ
      rw [mem_powersetCard]
      refine ⟨subset_univ _, ?_⟩
      rw [(mem_filter.1 hχ).2.symm, card_filter, Fintype.sum_prod_type]
      refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
      cases χ i j <;> rfl
    · intro χ _ χ' _ h
      funext i j
      have := congrArg (fun s => (i, j) ∈ s) h
      simp only [mem_filter, mem_univ, true_and] at this
      cases hχ : χ i j <;> cases hχ' : χ' i j <;> simp_all
    · intro s hs
      refine ⟨fun i j => decide ((i, j) ∈ s), ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [← (mem_powersetCard.1 hs).2, ← Fintype.sum_prod_type' (fun i j => (decide ((i, j) ∈ s)).toNat)]
        have : ∀ x : Fin N × Fin c, (decide ((x.1, x.2) ∈ s)).toNat = if x ∈ s then 1 else 0 := by
          intro x; by_cases h : x ∈ s <;> simp [h]
        simp only [this, sum_boole, Nat.cast_id]
        congr 1; ext x; simp
      · ext ij; simp
  rw [key, card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- **Entropy A5, explicit.** One g; for each c and arbitrarily long t, one b
serves every prefix p of length ⌊t/8⌋ of weight s with s + N ≤ a, with at
least 2^N·C(Nc, a−s−N)/(5gt) distinct primitive high cycle starts. -/
theorem entropy_binom (M L r : ℕ) (pm : 0 < M) (cr : r.Coprime M) :
    ∃ g, 0 < g ∧ g.Coprime 6 ∧ ∀ c N0, ∃ t a b : ℕ, N0 ≤ t ∧ L < b ∧ b%M = r%M ∧ b%2 = 1 ∧
      b%3 ≠ 0 ∧ Combined.Scale L g t a b ∧ ∀ p : List Bool, p.length = t/8 →
        Family.count p + (t - t/8)/(c+2) ≤ a →
        ∃ X : List ℕ, X.Nodup ∧
          2^((t - t/8)/(c+2)) * (((t - t/8)/(c+2))*c).choose (a - Family.count p - (t - t/8)/(c+2))
            ≤ 5*g*t*X.length ∧
          ∀ x ∈ X, ∃ tail : List Bool, x.Coprime b ∧ Family.trace b x (p++tail) x ∧
            (p++tail).length = t ∧ Family.count (p++tail) = a ∧ ∀ k, L*b < Family.runB b x k := by
  classical
  obtain ⟨g, g0, gc, fr⟩ := entropy M L r pm cr
  refine ⟨g, g0, gc, fun c N0 => ?_⟩
  obtain ⟨t, a, b, h1, h2, h3, h4, h5, scale, all⟩ := fr c N0
  refine ⟨t, a, b, h1, h2, h3, h4, h5, scale, fun p pl hw => ?_⟩
  obtain ⟨X, nd, bd, gd⟩ := all p pl
  refine ⟨X, nd, ?_, gd⟩
  have e : #{χ : Fin ((t - t/8)/(c+2)) → Fin c → Bool | Family.count p + ones (cls (chunks χ)) = a} =
      (((t - t/8)/(c+2))*c).choose (a - Family.count p - (t - t/8)/(c+2)) := by
    rw [← card_weight]
    congr 1; apply filter_congr; intro χ _
    rw [ones_chunks]; omega
  rwa [e] at bd

/-- For sufficiently wide blocks the count is strictly positive
simultaneously for all prefixes. No feasibility premise on p. -/
theorem entropy_all (M L r : ℕ) (pm : 0 < M) (cr : r.Coprime M) :
    ∃ g, 0 < g ∧ g.Coprime 6 ∧ ∀ c ≥ 14, ∀ N0, ∃ t a b : ℕ,
      N0 ≤ t ∧ L < b ∧ b%M = r%M ∧ b%2 = 1 ∧ b%3 ≠ 0 ∧
      Combined.Scale L g t a b ∧ ∀ p : List Bool, p.length = t/8 →
        let N := (t - t/8)/(c+2)
        ∃ X : List ℕ, X.Nodup ∧ 0 < X.length ∧
          2^N * (N*c).choose (a - Family.count p - N) ≤ 5*g*t*X.length ∧
          ∀ x ∈ X, ∃ tail : List Bool, x.Coprime b ∧ Family.trace b x (p++tail) x ∧
            (p++tail).length = t ∧ Family.count (p++tail) = a ∧
            ∀ k, L*b < Family.runB b x k := by
  obtain ⟨g, pg, cg, f⟩ := entropy_binom M L r pm cr
  refine ⟨g, pg, cg, fun c hc N0 => ?_⟩
  obtain ⟨t,a,b,ht,l,m,o,u,s,v⟩ := f c (N0 + 32*(c+2))
  refine ⟨t,a,b,by omega,l,m,o,u,s,fun p pl => ?_⟩
  let N := (t - t/8)/(c+2)
  have e : (c+2)*N + (t-t/8)%(c+2) = t-t/8 := Nat.div_add_mod ..
  have w := Nat.mod_lt (t-t/8) (show 0<c+2 by omega)
  have h := Nat.mul_le_mul_right N (show 16 ≤ c+2 by omega)
  have cp := Combined.count_le p
  have lo := s.low
  have hi := s.high
  have fits : Family.count p + N ≤ a := by omega
  have room : a - Family.count p - N ≤ N*c := by
    have hn : 16*N ≤ t := by omega
    rw [Nat.add_mul, Nat.mul_comm c] at e
    omega
  obtain ⟨X,nd,bd,gd⟩ := v p pl fits
  refine ⟨X,nd,?_,bd,gd⟩
  exact Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le
    (Nat.mul_pos (Nat.pow_pos (by decide : 0<2)) (Nat.choose_pos room)) bd)

end Collatz.SieveProof
