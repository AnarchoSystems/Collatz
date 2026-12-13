import Sieve.BlockSieve
import Sieve.Positive

/-! **Entropy form of A5 (queue item F2), exact finite statement.**

There is one g for all chunk lengths c. For each c and arbitrarily long t,
one b ≡ r mod M serves every prefix p of length
⌊t/8⌋, and the number of distinct starts of primitive T_b cycles of length t
above L·b that begin with p is at least 2^N · #classes / (5gt). Here the
completion is a zero pad followed by N = ⌊(t − ⌊t/8⌋)/(c+2)⌋ blocks, each a
mixed slot (10 or 01) and c free bits, and #classes counts the free-bit
choices with total weight a. The binomial count of the classes and the
resulting exponent are separate, informal asymptotics (QUEUE F2). -/
namespace Collatz.SieveProof
open Finset Slots

def chunks {N c : ℕ} (χ : Fin N → Fin c → Bool) : List (List Bool) :=
  List.ofFn (fun i => List.ofFn (χ i))

lemma chunks_len {N c : ℕ} (χ : Fin N → Fin c → Bool) : ∀ x ∈ chunks χ, x.length = c := by
  intro x hx
  simp only [chunks, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  simp

lemma chunks_length {N c : ℕ} (χ : Fin N → Fin c → Bool) : (chunks χ).length = N := by
  simp [chunks]

lemma chunks_inj {N c : ℕ} {χ χ' : Fin N → Fin c → Bool} (h : chunks χ = chunks χ') : χ = χ' := by
  have := List.ofFn_injective h
  funext i
  exact List.ofFn_injective (congrFun this i)

lemma card_cast {n N : ℕ} (h : n = N) (P : List Bool → Prop) [DecidablePred P] :
    #{ε : Fin n → Bool | P (List.ofFn ε)} = #{ε : Fin N → Bool | P (List.ofFn ε)} := by
  subst h; rfl

theorem entropy (M L r : ℕ) (pm : 0 < M) (cr : r.Coprime M) :
    ∃ g, 0 < g ∧ g.Coprime 6 ∧ ∀ c N0, ∃ t a b : ℕ, N0 ≤ t ∧ L < b ∧ b%M = r%M ∧ b%2 = 1 ∧
      b%3 ≠ 0 ∧ Combined.Scale L g t a b ∧ ∀ p : List Bool, p.length = t/8 →
        ∃ X : List ℕ, X.Nodup ∧
          2^((t - t/8)/(c+2)) * #{χ : Fin ((t - t/8)/(c+2)) → Fin c → Bool |
            Family.count p + ones (cls (chunks χ)) = a} ≤ 5*g*t*X.length ∧
          ∀ x ∈ X, ∃ tail : List Bool, x.Coprime b ∧ Family.trace b x (p++tail) x ∧
            (p++tail).length = t ∧ Family.count (p++tail) = a ∧ ∀ k, L*b < Family.runB b x k := by
  classical
  obtain ⟨g, g0, gc, fr⟩ := Combined.frame_gen M L r pm cr
  refine ⟨g, g0, gc, fun c N0 => ?_⟩
  have hK : 2 ≤ 2^(c+2)+3^(c+1) := by
    have := Nat.one_le_two_pow (n := c+2); have := Nat.one_le_pow (c+1) 3 (by norm_num); omega
  obtain ⟨Mc, hMc⟩ := cos_half _ hK
  obtain ⟨K0, hK0⟩ := eventually_poly (8*(c+2)*(Mc*(g+12)*(g+1+9*(g+4)*(2*c+5)) + g+4))
  have ev : ∀ u ≥ K0, 8*(c+2)*(Mc*(g+12)*(g+1+9*(g+4)*(2*c+5)) + g+4)*u^4 ≤ 2^u := by
    intro u hu; have := hK0 u hu; rwa [mul_assoc] at this ⊢
  obtain ⟨t, a, b, Tt, lb, bM, ob, b3, a_t, t2a, a43, scale, D, hD, cD, gD, eDb, all⟩ :=
    fr (2^(K0 + 4) + 8*(c+2) + N0)
  have N0t : N0 ≤ t := le_trans (Nat.le_add_left _ _) Tt
  refine ⟨t, a, b, N0t, lb, bM, ob, b3, scale, fun p pl => ?_⟩
  have T1 : 2^(K0+4) ≤ t := le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) Tt
  obtain ⟨u, tu, ut, hpar⟩ := block_parameters g c Mc _ t ev T1
  set N := (t - t/8)/(c+2) with hNdef
  set pad := (t - t/8)%(c+2) with hpad
  have dm : (c+2)*N + pad = t - t/8 := Nat.div_add_mod _ _
  have pc : pad < c+2 := Nat.mod_lt _ (by omega)
  have Tt' : 8*(c+2) ≤ t := le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) Tt
  have hN : t ≤ 4*(c+2)*N := by
    have : t/8 ≤ t := Nat.div_le_self _ _
    have : 8*(t/8) ≤ t := Nat.mul_div_le t 8
    rw [mul_assoc]; omega
  obtain ⟨hlN, hrunN⟩ := hpar N hN
  set l := g+2*u+2 with hl
  set R := 4*u+5 with hR
  set bb := 2+g+u*(R+1) with hbb
  set H := g + R*(l*(2*c+5)) with hH
  -- arithmetic data as in `census_sieve`
  have D0 : D ≠ 0 := by rintro rfl; simp at cD
  have gle : g ≤ D := Nat.le_of_dvd (Nat.pos_of_ne_zero D0) gD
  have D2 : D.Coprime 2 := Nat.Coprime.coprime_dvd_right (by norm_num) cD
  have D3 : D.Coprime 3 := Nat.Coprime.coprime_dvd_right (by norm_num) cD
  have g2 : g.Coprime 2 := Nat.Coprime.coprime_dvd_right (by norm_num) gc
  have g3 : g.Coprime 3 := Nat.Coprime.coprime_dvd_right (by norm_num) gc
  set Q := D/g with hQ
  have Q0 : Q ≠ 0 := (Nat.div_pos gle g0).ne'
  have QD : Q ∣ D := Nat.div_dvd_of_dvd gD
  set S := Q.primeFactors
  have hS : ∀ q ∈ S, q.Prime ∧ q.Coprime 2 ∧ q.Coprime 3 := by
    intro q hq
    obtain ⟨qp, qQ, _⟩ := Nat.mem_primeFactors.1 hq
    exact ⟨qp, Nat.Coprime.coprime_dvd_left (qQ.trans QD) D2,
      Nat.Coprime.coprime_dvd_left (qQ.trans QD) D3⟩
  have cS : S.card ≤ t := by
    have h1 : 2^S.card ≤ ∏ q ∈ S, q :=
      Finset.pow_card_le_prod S id 2 (fun q hq => (hS q hq).1.two_le)
    have h2 : ∏ q ∈ S, q ≤ Q := Nat.le_of_dvd (Nat.pos_of_ne_zero Q0) (Nat.prod_primeFactors_dvd Q)
    have h3 : Q ≤ D := Nat.div_le_self D g
    have : 2^S.card < 2^t := by omega
    exact ((Nat.pow_lt_pow_iff_right (by norm_num)).1 this).le
  -- the words
  set y := p ++ List.replicate pad false
  let word : (Fin N → Fin c → Bool) → (Fin N → Bool) → List Bool :=
    fun χ ε => fill (blockCls y (chunks χ)) (List.ofFn ε)
  have word_eq : ∀ χ ε, word χ ε = p ++ (List.replicate pad false ++ fill (cls (chunks χ)) (List.ofFn ε)) := by
    intro χ ε; simp only [word, blockCls, fill_bits, y, List.append_assoc]
  have word_len : ∀ χ ε, (word χ ε).length = t := by
    intro χ ε
    rw [word_eq]; simp only [List.length_append, List.length_replicate, length_fill]
    rw [len_cls c _ (chunks_len χ), chunks_length, pl]
    have : t/8 ≤ t := Nat.div_le_self _ _
    rw [Nat.mul_comm]; omega
  have word_count : ∀ χ ε, Family.count (word χ ε) = Family.count p + ones (cls (chunks χ)) := by
    intro χ ε
    simp only [word, count_fill, blockCls, ones_bits, y, Pump.count_append, count_zeros, add_zero]
  let good : (Fin N → Fin c → Bool) → (Fin N → Bool) → Prop := fun χ ε =>
    g ∣ Family.correction (word χ ε) ∧ ∀ q ∈ S, ¬ g*q ∣ Family.correction (word χ ε)
  let classes := (univ : Finset (Fin N → Fin c → Bool)).filter
    (fun χ => Family.count p + ones (cls (chunks χ)) = a)
  let G : (Fin N → Fin c → Bool) → Finset (Fin N → Bool) := fun χ => univ.filter (good χ)
  -- per class
  have per : ∀ χ, 2^N ≤ 5*g*t*#(G χ) := by
    intro χ
    have hnN : (slots (blockCls y (chunks χ))).length = N := by
      rw [length_slots_block, chunks_length]
    have l0 : 0 < l := by omega
    have bs := block_sieve y (chunks χ) c g l R H S (chunks_len χ) g0 g2 g3 hS ⟨2*u+2, by omega⟩
      (block_modulus g c l R) (by rw [chunks_length]; exact hlN) l0
    simp only at bs
    have mS : (S.filter (· < l*6^(l*(c+2))+1)).card ≤ S.card := card_filter_le _ _
    have pos := positive_gen g (slots (blockCls y (chunks χ))).length u
      (S.filter (· < l*6^(l*(c+2))+1)).card S.card l R bb
      ((slots (blockCls y (chunks χ))).length/(H+1)) Mc
      (Real.cos (Real.pi/(2^(c+2)+3^(c+1) : ℕ))) (cosK_nonneg hK) (cosK_le_one _) hMc g0
      (by omega) (by omega) rfl rfl rfl (by rw [hnN]; exact hlN) (by rw [hnN]; exact hrunN)
    have cnt := pos.trans bs
    rw [card_cast hnN (fun v => g ∣ Family.correction (fill (blockCls y (chunks χ)) v) ∧
      ∀ q ∈ S, ¬ g*q ∣ Family.correction (fill (blockCls y (chunks χ)) v))] at cnt
    rw [hnN] at cnt
    have e : #{ε : Fin N → Bool | g ∣ Family.correction (fill (blockCls y (chunks χ)) (List.ofFn ε)) ∧
        ∀ q ∈ S, ¬ g*q ∣ Family.correction (fill (blockCls y (chunks χ)) (List.ofFn ε))} = #(G χ) := rfl
    rw [e] at cnt
    have u2 : (2:ℝ)^u ≤ 2*t := by exact_mod_cast ut
    have g0' : (0:ℝ) < g := by exact_mod_cast g0
    have t0 : (0:ℝ) < t := by
      have : 0 < t := by have := Nat.one_le_two_pow (n := u); omega
      exact_mod_cast this
    have l1 : 31/64 * (2^N/(g*(2*t))) ≤ 31/64 * ((2:ℝ)^N/(g*2^u)) := by gcongr
    have : (2:ℝ)^N ≤ 5*g*t*#(G χ) := by
      have e : 31/64 * ((2:ℝ)^N/(g*(2*t))) = (31/128) * (2^N/(g*t)) := by field_simp; ring
      have := l1.trans cnt
      rw [e] at this
      have gt : (0:ℝ) < g*t := by positivity
      have h2 : (2:ℝ)^N = (2^N/(g*t))*(g*t) := (div_mul_cancel₀ _ gt.ne').symm
      have c0 : (0:ℝ) ≤ #(G χ) := Nat.cast_nonneg _
      rw [h2]
      have : 2^N/(g*t) ≤ (128/31:ℝ)*#(G χ) := by linarith
      calc (2:ℝ)^N/(g*t)*(g*t) ≤ (128/31:ℝ)*#(G χ)*(g*t) := by gcongr
        _ ≤ 5*g*t*#(G χ) := by nlinarith
    exact_mod_cast this
  -- all good words
  let P := classes.sigma G
  let W := P.toList.map (fun σ => word σ.1 σ.2)
  have Wnd : W.Nodup := by
    apply (Finset.nodup_toList P).map_on
    intro σ _ σ' _ h
    rw [word_eq, word_eq] at h
    have h' := List.append_cancel_left (List.append_cancel_left h)
    obtain ⟨e1, e2⟩ := fill_cls_inj _ _ _ _ c (chunks_len σ.1) (chunks_len σ'.1)
      (by rw [chunks_length, chunks_length]) (by simp [chunks_length]) (by simp [chunks_length]) h'
    have e1' := chunks_inj e1
    have e2' := List.ofFn_injective e2
    exact Sigma.ext e1' (heq_of_eq e2')
  have Wgood : ∀ v ∈ W, v.length = t ∧ Family.count v = a ∧ g ∣ Family.correction v ∧
      (Family.correction v/g).Coprime (D/g) ∧
      ∃ tail, v = p ++ tail := by
    intro v hv
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hv
    rw [Finset.mem_toList, Finset.mem_sigma] at hσ
    obtain ⟨hc, hg⟩ := hσ
    have hc' := (mem_filter.1 hc).2
    obtain ⟨_, gw, nw⟩ := mem_filter.1 hg
    refine ⟨word_len _ _, by rw [word_count]; exact hc', gw, ?_, ⟨_, word_eq _ _⟩⟩
    apply Nat.coprime_of_dvd
    intro k hk h1 h2
    have kS : k ∈ S := Nat.mem_primeFactors.2 ⟨hk, h2, Q0⟩
    apply nw k kS
    have := mul_dvd_mul_left g h1
    rwa [Nat.mul_div_cancel' gw] at this
  let X := W.map (fun v => Family.correction v / g)
  refine ⟨X, ?_, ?_, ?_⟩
  · apply Wnd.map_on
    intro v hv v' hv' e
    obtain ⟨l1, c1, g1, o1, _⟩ := Wgood v hv
    obtain ⟨l2, c2, g2', o2, _⟩ := Wgood v' hv'
    obtain ⟨_, t1, _⟩ := all v l1 c1 g1 o1
    obtain ⟨_, t2, _⟩ := all v' l2 c2 g2' o2
    rw [e] at t1
    exact Combined.trace_word v v' (by rw [l1, l2]) t1 t2
  · have hsum : #classes * 2^N ≤ ∑ χ ∈ classes, 5*g*t*#(G χ) := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum (fun χ _ => per χ)
    rw [← Finset.mul_sum, ← Finset.card_sigma] at hsum
    have : X.length = #P := by simp [X, W]
    rw [this, mul_comm]
    exact hsum
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    obtain ⟨l1, c1, g1, o1, tail, rfl⟩ := Wgood v hv
    obtain ⟨cb, tr, hi⟩ := all _ l1 c1 g1 o1
    exact ⟨tail, cb, tr, l1, c1, hi⟩

end Collatz.SieveProof
