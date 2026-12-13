import Sieve.Main
import Collatz.Census

/-! Parameter choice for the sieve and the proof of `Combined.Sieve`. -/
namespace Collatz.SieveProof
open Finset

/-- With X = 2^u ≥ t+1, l = g+2u+2, R = 4u+5 and enough Fourier decay, the
core lower bound is positive. -/
lemma positive (g n u m s l R H b : ℕ) (g0 : 0 < g) (hm : m+1 ≤ 2^u) (hs : s ≤ 2^u)
    (el : l = g+2*u+2) (eR : R = 4*u+5) (eb : b = 2+g+u*(R+1)) (hl : l ≤ n)
    (hn : 12*b ≤ n/(H+1)) :
    31/64 * (2^n/(g*2^u)) ≤ 2^n/g * (1/((m:ℝ)+1) - Real.log ((m:ℝ)+1)^(R+1)/(R+1).factorial)
      - ((m:ℝ)+1)^R * (2^n * κ^(n/(H+1))) - s * 2^(n-l) := by
  set X : ℝ := 2^u with hX
  have X0 : 0 < X := by positivity
  have hmX : (m:ℝ)+1 ≤ X := by rw [hX]; exact_mod_cast hm
  have hsX : (s:ℝ) ≤ X := by rw [hX]; exact_mod_cast hs
  have gG : (g:ℝ) ≤ 2^g := by exact_mod_cast (Nat.lt_two_pow_self).le
  have g0' : (0:ℝ) < g := by exact_mod_cast g0
  -- main term
  have T1 : 1/X ≤ 1/((m:ℝ)+1) := by gcongr
  have T2 : Real.log ((m:ℝ)+1)^(R+1)/(R+1).factorial ≤ 1/(64*X) := by
    set σ := Real.log ((m:ℝ)+1)
    have σ0 : 0 ≤ σ := Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg m))
    have σu : σ ≤ u := by
      have : σ ≤ Real.log X := Real.log_le_log (by positivity) hmX
      rw [hX, Real.log_pow] at this
      have := Real.log_two_lt_d9
      have : (u:ℝ) * Real.log 2 ≤ u := by
        have : (0:ℝ) ≤ u := by positivity
        nlinarith
      linarith
    have e := Real.pow_div_factorial_le_exp (2*σ) (by positivity) (R+1)
    have e2 : Real.exp (2*σ) ≤ X^3 := by
      have : Real.exp (2*σ) ≤ Real.exp (2*u) := Real.exp_le_exp.2 (by linarith)
      refine this.trans ?_
      rw [show 2*(u:ℝ) = u*2 by ring, Real.exp_nat_mul, hX, ← pow_mul, mul_comm u 3, pow_mul]
      apply pow_le_pow_left₀ (Real.exp_pos 2).le
      have := Real.exp_one_lt_d9
      have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; nlinarith [Real.exp_pos 1]
    rw [mul_pow] at e
    have f0 : (0:ℝ) < (R+1).factorial := by exact_mod_cast Nat.factorial_pos _
    have p2 : (2:ℝ)^(R+1) = 64 * X^4 := by
      rw [eR, hX, show 4*u+5+1 = 6+u*4 by ring, pow_add, pow_mul]; norm_num
    rw [p2, mul_div_assoc] at e
    have h := e.trans e2
    have h' : σ^(R+1)/(R+1).factorial ≤ X^3/(64*X^4) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    calc _ ≤ X^3/(64*X^4) := h'
      _ = 1/(64*X) := by field_simp
  -- Fourier errors
  have T3 : ((m:ℝ)+1)^R * κ^(n/(H+1)) ≤ 1/(4*2^g*X) := by
    have k1 : κ^(n/(H+1)) ≤ κ^(12*b) := pow_le_pow_of_le_one κ_pos.le κ_lt_one.le hn
    have k2 : κ^(12*b) ≤ (1/2)^b := by
      rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg κ_pos.le _) κ_twelve b
    have k3 : ((m:ℝ)+1)^R ≤ X^R := by gcongr
    have hb : (2:ℝ)^b = 4*2^g*X^R*X := by
      rw [eb, hX, ← pow_mul, show 2+g+u*(R+1) = 2+g+u*R+u by ring, pow_add, pow_add, pow_add]; norm_num
    have : (1/2:ℝ)^b = 1/(4*2^g*X^R*X) := by rw [one_div_pow, hb]
    rw [this] at k2
    calc ((m:ℝ)+1)^R * κ^(n/(H+1)) ≤ X^R * (1/(4*2^g*X^R*X)) := by
          apply mul_le_mul k3 (k1.trans k2) (pow_nonneg κ_pos.le _) (by positivity)
      _ = 1/(4*2^g*X) := by field_simp
  -- large primes
  have T4 : (s:ℝ) * 2^(n-l) ≤ 2^n/(4*2^g*X) := by
    have : (2:ℝ)^n = 2^(n-l)*2^l := by rw [← pow_add]; congr 1; omega
    have hl2 : (2:ℝ)^l = 4*2^g*X*X := by
      rw [el, hX, show g+2*u+2 = g+u+u+2 by ring, pow_add, pow_add, pow_add]; ring
    rw [this, hl2, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hsX (by positivity : (0:ℝ) ≤ 2^(n-l)*(4*2^g*X))
    nlinarith
  set N : ℝ := 2^n
  have N0 : 0 < N := by positivity
  have a1 : N/g * (1/X - 1/(64*X)) ≤ N/g * (1/((m:ℝ)+1) - Real.log ((m:ℝ)+1)^(R+1)/(R+1).factorial) := by
    gcongr
  have a2 : ((m:ℝ)+1)^R * (N * κ^(n/(H+1))) ≤ N/(4*g*X) := by
    have : N * (1/(4*2^g*X)) ≤ N/(4*g*X) := by
      rw [mul_one_div]; gcongr
    nlinarith
  have a3 : (s:ℝ) * 2^(n-l) ≤ N/(4*g*X) := T4.trans (by gcongr)
  have k1 : N/g * (1/X - 1/(64*X)) = (63/64) * (N/(g*X)) := by field_simp; ring
  have k2 : N/(4*g*X) = (1/4) * (N/(g*X)) := by field_simp
  linarith

lemma eventually_poly (C : ℕ) : ∃ K, ∀ u ≥ K, C*u^4 ≤ 2^u := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 4 (r := 2) (by norm_num)
  have ev := (tendsto_order.1 h).2 (1/((C:ℝ)+1)) (by positivity)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 ev
  refine ⟨K, fun u hu => ?_⟩
  have := hK u hu
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at this
  have : (C:ℝ)*u^4 ≤ 2^u := by nlinarith [pow_nonneg (Nat.cast_nonneg u : (0:ℝ) ≤ u) 4]
  exact_mod_cast this

lemma poly_bound (g u : ℕ) (hu : 1 ≤ u) :
    12*(2+g+u*(4*u+5+1))*(3*(g+2*(g+2*u+2)*(4*u+5))+1) + (g+2*u+2) ≤
      (12*(g+12)*(57*g+217)+g+4)*u^4 := by
  have u2 : u ≤ u^2 := by nlinarith
  have u12 : 1 ≤ u^2 := by nlinarith
  have hb : 2+g+u*(4*u+5+1) ≤ (g+12)*u^2 := by nlinarith
  have hH : 3*(g+2*(g+2*u+2)*(4*u+5))+1 ≤ (57*g+217)*u^2 := by nlinarith
  have hl : g+2*u+2 ≤ (g+4)*u^4 := by
    have : u ≤ u^4 := by nlinarith
    have : 1 ≤ u^4 := by nlinarith
    nlinarith
  have := Nat.mul_le_mul (Nat.mul_le_mul_left 12 hb) hH
  have e : 12*((g+12)*u^2)*((57*g+217)*u^2) = 12*(g+12)*(57*g+217)*u^4 := by ring
  rw [e] at this
  nlinarith

lemma modulus_bound (g l R : ℕ) : g*(4^l)^R*3^(3*(g+2*l*R)) < 4^(3*(g+2*l*R)) := by
  have ga : g*(4^l)^R < 2^(g+2*l*R) := by
    rw [pow_add, show (4:ℕ)^l = 2^(2*l) by rw [pow_mul]; norm_num, ← pow_mul, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
  generalize g+2*l*R = a at ga ⊢
  generalize g*(4^l)^R = q at ga ⊢
  calc q*3^(3*a) < 2^a*3^(3*a) := Nat.mul_lt_mul_of_pos_right ga (by positivity)
    _ ≤ 4^(3*a) := by
      rw [pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (by norm_num) _

lemma parameters (g t K : ℕ) (hK : ∀ u ≥ K, 16*(12*(g+12)*(57*g+217)+g+4)*u^4 ≤ 2^u)
    (ht : 2^(K+4) ≤ t) :
    ∃ u, t+1 ≤ 2^u ∧ 2^u ≤ 2*t ∧ g+2*u+2 ≤ t/8 ∧
      12*(2+g+u*(4*u+5+1)) ≤ (t/8)/(3*(g+2*(g+2*u+2)*(4*u+5))+1) := by
  have t0 : t ≠ 0 := by have := Nat.one_le_two_pow (n := K+4); omega
  have jK : K+4 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by norm_num) ht
  have tu : t+1 ≤ 2^(Nat.log 2 t + 1) := Nat.lt_pow_succ_log_self (by norm_num) t
  have jt : 2^(Nat.log 2 t) ≤ t := Nat.pow_log_le_self 2 t0
  generalize Nat.log 2 t = j at jK tu jt
  refine ⟨j+1, tu, by rw [pow_succ]; omega, ?_⟩
  have pb := poly_bound g (j+1) (by omega)
  have ku := hK (j+1) (by omega)
  rw [pow_succ 2 j, mul_assoc] at ku
  generalize 12*(2+g+(j+1)*(4*(j+1)+5+1)) = B at pb ⊢
  generalize g+2*(g+2*(j+1)+2)*(4*(j+1)+5) = Y at pb ⊢
  generalize (12*(g+12)*(57*g+217)+g+4)*(j+1)^4 = P at pb ku
  have : B*(3*Y+1) + (g+2*(j+1)+2) ≤ t/8 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have : 16*P ≤ 2^j*2 := ku
    omega
  refine ⟨by omega, ?_⟩
  rw [Nat.le_div_iff_mul_le (by omega)]; omega

/-- **Sections 3–4 of Collatz/A5.md.** The sieve input of `Combined.combined` holds. -/
theorem census_sieve (g : ℕ) (g0 : 0 < g) (gc : g.Coprime 6) : Combined.SieveCount g := by
  obtain ⟨K, hK⟩ := eventually_poly (16*(12*(g+12)*(57*g+217)+g+4))
  refine ⟨2^(K+4), ?_⟩
  intro t D p o z ht hp hlen hD hDc hgD
  obtain ⟨u, tu, ut, hln, hnH⟩ := parameters g t K hK ht
  have hHq := modulus_bound g (g+2*u+2) (4*u+5)
  generalize hn : t/8 = n at hln hnH
  generalize hl : g+2*u+2 = l at hln hnH hHq
  generalize hR : 4*u+5 = R at hnH hHq
  generalize hH : 3*(g+2*l*R) = H at hHq hnH
  generalize hb : 2+g+u*(R+1) = b at hnH
  -- the arithmetic data
  have D0 : D ≠ 0 := by rintro rfl; simp at hDc
  have gD : g ≤ D := Nat.le_of_dvd (Nat.pos_of_ne_zero D0) hgD
  generalize hQ : D/g = Q
  have Q0 : Q ≠ 0 := hQ ▸ (Nat.div_pos gD g0).ne'
  have QD : Q ∣ D := hQ ▸ Nat.div_dvd_of_dvd hgD
  have D2 : D.Coprime 2 := Nat.Coprime.coprime_dvd_right (by norm_num) hDc
  have D3 : D.Coprime 3 := Nat.Coprime.coprime_dvd_right (by norm_num) hDc
  have g2 : g.Coprime 2 := Nat.Coprime.coprime_dvd_right (by norm_num) gc
  have g3 : g.Coprime 3 := Nat.Coprime.coprime_dvd_right (by norm_num) gc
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
    have h3 : Q ≤ D := hQ ▸ Nat.div_le_self D g
    have : 2^S.card < 2^t := by omega
    exact ((Nat.pow_lt_pow_iff_right (by norm_num)).1 this).le
  generalize hU' : 2^p.length*3^o = U
  generalize hA : Family.correction (PairSums.word p (List.replicate n false) o z) = A
  have hU : ∀ q : ℕ, q.Coprime 2 → q.Coprime 3 → q.Coprime U := fun q h2 h3 => hU' ▸
    Nat.Coprime.mul_right (Nat.Coprime.pow_right _ h2) (Nat.Coprime.pow_right _ h3)
  have hc := core g n U A l R H S g0 g2 g3 hU hS (by rw [← hR]; exact ⟨2*u+2, by ring⟩) hln hHq
  dsimp only at hc
  have mS : (S.filter (· < 4^l)).card ≤ S.card := card_filter_le _ _
  have pos := positive g n u (S.filter (· < 4^l)).card S.card l R H b g0 (by omega) (by omega)
    hl.symm hR.symm hb.symm hln hnH
  have cnt := pos.trans hc
  set G := (univ : Finset (Fin n → Bool)).filter
    (fun ε => g ∣ A + U*pairSum n ε ∧ ∀ p ∈ S, ¬ g*p ∣ A + U*pairSum n ε) with hG
  have bridge (ε : Fin n → Bool) :
      Family.correction (PairSums.word p (List.ofFn ε) o z) = A + U*pairSum n ε := by
    rw [PairSums.word_correction, List.length_ofFn, value_ofFn, hA, hU']; ring
  refine ⟨G.toList.map List.ofFn, (Finset.nodup_toList G).map List.ofFn_injective, ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList]
    have u2 : (2:ℝ)^u ≤ 2*t := by exact_mod_cast ut
    have g0' : (0:ℝ) < g := by exact_mod_cast g0
    have t0 : (0:ℝ) < t := by
      have : 0 < t := by have := Nat.one_le_two_pow (n := u); omega
      exact_mod_cast this
    have l1 : 31/64 * (2^n/(g*(2*t))) ≤ 31/64 * ((2:ℝ)^n/(g*2^u)) := by gcongr
    have : (2:ℝ)^n ≤ 5*g*t*G.card := by
      have e : 31/64 * ((2:ℝ)^n/(g*(2*t))) = (31/128) * (2^n/(g*t)) := by field_simp; ring
      have := l1.trans cnt
      rw [e] at this
      have gt : (0:ℝ) < g*t := by positivity
      have h2 : (2:ℝ)^n = (2^n/(g*t))*(g*t) := (div_mul_cancel₀ _ gt.ne').symm
      have c0 : (0:ℝ) ≤ G.card := Nat.cast_nonneg _
      rw [h2]
      have : 2^n/(g*t) ≤ (128/31:ℝ)*G.card := by linarith
      calc (2:ℝ)^n/(g*t)*(g*t) ≤ (128/31:ℝ)*G.card*(g*t) := by gcongr
        _ ≤ 5*g*t*G.card := by nlinarith
    exact_mod_cast this
  · intro w hw
    obtain ⟨ε, hε, rfl⟩ := List.mem_map.1 hw
    rw [Finset.mem_toList, hG, mem_filter] at hε
    obtain ⟨_, hε⟩ := hε
    refine ⟨by simp [hn], bridge ε ▸ hε.1, ?_⟩
    rw [bridge]
    apply Nat.coprime_of_dvd
    intro k hk h1 h2
    have kS : k ∈ S := Nat.mem_primeFactors.2 ⟨hk, h2, Q0⟩
    apply hε.2 k kS
    have := mul_dvd_mul_left g h1
    rwa [Nat.mul_div_cancel' hε.1] at this

theorem sieve (g : ℕ) (g0 : 0 < g) (gc : g.Coprime 6) : Combined.Sieve g :=
  Combined.sieve_of_count (census_sieve g g0 gc)

/-- **A5, unconditional.** For every modulus M, residue r prime to M,
bound L and parity prefix q, some primitive cycle of T_b with b ≡ r mod M,
b > L, has its minimum above L·b and its parity word begins with q. -/
theorem combined (M L r : ℕ) (pm : 0 < M) (cr : r.Coprime M) (q : List Bool) :
    ∃ b x : ℕ, ∃ tail : List Bool, L < b ∧ b % M = r % M ∧ b % 2 = 1 ∧ b % 3 ≠ 0 ∧
      x.Coprime b ∧ Family.trace b x (q ++ tail) x ∧ ∀ k, L*b < Family.runB b x k :=
  Combined.combined M L r pm cr q sieve

/-- **A5, uniform in the prefix, unconditional.** For arbitrarily long t one
b serves every prefix of length t/8. The paper's per-prefix count of
cycles is not formalized. -/
theorem uniform (M L r : ℕ) (pm : 0 < M) (cr : r.Coprime M) (N0 : ℕ) :
    ∃ t b : ℕ, N0 ≤ t ∧ L < b ∧ b % M = r % M ∧ b % 2 = 1 ∧ b % 3 ≠ 0 ∧
      ∀ p : List Bool, p.length = t/8 → ∃ x : ℕ, ∃ tail : List Bool, x.Coprime b ∧
        Family.trace b x (p ++ tail) x ∧ (p ++ tail).length = t ∧ ∀ k, L*b < Family.runB b x k :=
  Combined.uniform M L r pm cr N0 sieve

/-- **A5, the paper claim, unconditional.** One g; for arbitrarily long t a
single b serves every prefix of length t/8 with at least 2^(t/8)/(5gt)
distinct starts on primitive T_b cycles above L·b (paper: 3g(t+1)). -/
theorem census (M L r : ℕ) (pm : 0 < M) (cr : r.Coprime M) :
    ∃ g, 0 < g ∧ ∀ N0, ∃ t b : ℕ, N0 ≤ t ∧ L < b ∧ b % M = r % M ∧ b % 2 = 1 ∧ b % 3 ≠ 0 ∧
      ∀ p : List Bool, p.length = t/8 → ∃ X : List ℕ, X.Nodup ∧
        2^(t/8) ≤ 5*g*t*X.length ∧ ∀ x ∈ X, ∃ tail : List Bool, x.Coprime b ∧
          Family.trace b x (p ++ tail) x ∧ (p ++ tail).length = t ∧
            ∀ k, L*b < Family.runB b x k :=
  Combined.census M L r pm cr census_sieve

end Collatz.SieveProof
