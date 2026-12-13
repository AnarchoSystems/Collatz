import Sieve.Final

/-! `positive` for a general decay factor (queue item F2). -/
namespace Collatz.SieveProof
open Finset

/-- `positive` with κ^(n/(H+1)) replaced by any ρ^r, 0 ≤ ρ ≤ 1, ρ^M ≤ 1/2, M·b ≤ r. -/
lemma positive_gen (g n u m s l R b r M : ℕ) (ρ : ℝ) (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (hM : ρ^M ≤ 1/2) (g0 : 0 < g) (hm : m+1 ≤ 2^u) (hs : s ≤ 2^u)
    (el : l = g+2*u+2) (eR : R = 4*u+5) (eb : b = 2+g+u*(R+1)) (hl : l ≤ n)
    (hn : M*b ≤ r) :
    31/64 * (2^n/(g*2^u)) ≤ 2^n/g * (1/((m:ℝ)+1) - Real.log ((m:ℝ)+1)^(R+1)/(R+1).factorial)
      - ((m:ℝ)+1)^R * (2^n * ρ^r) - s * 2^(n-l) := by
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
  have T3 : ((m:ℝ)+1)^R * ρ^r ≤ 1/(4*2^g*X) := by
    have k1 : ρ^r ≤ ρ^(M*b) := pow_le_pow_of_le_one ρ0 ρ1 hn
    have k2 : ρ^(M*b) ≤ (1/2)^b := by
      rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg ρ0 _) hM b
    have k3 : ((m:ℝ)+1)^R ≤ X^R := by gcongr
    have hb : (2:ℝ)^b = 4*2^g*X^R*X := by
      rw [eb, hX, ← pow_mul, show 2+g+u*(R+1) = 2+g+u*R+u by ring, pow_add, pow_add, pow_add]; norm_num
    have : (1/2:ℝ)^b = 1/(4*2^g*X^R*X) := by rw [one_div_pow, hb]
    rw [this] at k2
    calc ((m:ℝ)+1)^R * ρ^r ≤ X^R * (1/(4*2^g*X^R*X)) := by
          apply mul_le_mul k3 (k1.trans k2) (pow_nonneg ρ0 _) (by positivity)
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
  have a2 : ((m:ℝ)+1)^R * (N * ρ^r) ≤ N/(4*g*X) := by
    have : N * (1/(4*2^g*X)) ≤ N/(4*g*X) := by
      rw [mul_one_div]; gcongr
    nlinarith
  have a3 : (s:ℝ) * 2^(n-l) ≤ N/(4*g*X) := T4.trans (by gcongr)
  have k1 : N/g * (1/X - 1/(64*X)) = (63/64) * (N/(g*X)) := by field_simp; ring
  have k2 : N/(4*g*X) = (1/4) * (N/(g*X)) := by field_simp
  linarith

lemma cos_half (K : ℕ) (hK : 2 ≤ K) : ∃ M, Real.cos (Real.pi/K)^M ≤ 1/2 := by
  have Kr : (2:ℝ) ≤ K := by exact_mod_cast hK
  have pp := Real.pi_pos
  have p0 : 0 < Real.pi/K := by positivity
  have p1 : Real.pi/K ≤ Real.pi := div_le_self pp.le (by linarith)
  have lt : Real.cos (Real.pi/K) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) p1 p0
    rwa [Real.cos_zero] at this
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/2) lt
  exact ⟨M, hM.le⟩

/-- Q = l·6^(l(c+2)) + 1 and H = g + R·l·(2c+5) give g·Q^R < 3^H. -/
lemma block_modulus (g c l R : ℕ) :
    g*(l*6^(l*(c+2))+1)^R < 3^(g + R*(l*(2*c+5))) := by
  have q1 : l*6^(l*(c+2))+1 ≤ 3^(l*(2*c+5)) := by
    have a : l+1 ≤ 3^l := by
      have := Nat.lt_pow_self (n := l) (by norm_num : 1 < 3); omega
    have b : 6^(l*(c+2)) ≤ 9^(l*(c+2)) := Nat.pow_le_pow_left (by norm_num) _
    have e : 3^(l*(2*c+5)) = 3^l * 9^(l*(c+2)) := by
      rw [show (9:ℕ) = 3^2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
    rw [e]
    have one : 1 ≤ 6^(l*(c+2)) := Nat.one_le_pow _ _ (by norm_num)
    calc l*6^(l*(c+2))+1 ≤ (l+1)*6^(l*(c+2)) := by nlinarith
      _ ≤ 3^l * 9^(l*(c+2)) := Nat.mul_le_mul a b
  have g1 : g < 3^g := Nat.lt_pow_self (by norm_num)
  calc g*(l*6^(l*(c+2))+1)^R ≤ g*(3^(l*(2*c+5)))^R := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left q1 _)
    _ < 3^g*(3^(l*(2*c+5)))^R := by
        apply Nat.mul_lt_mul_of_pos_right g1 (by positivity)
    _ = 3^(g + R*(l*(2*c+5))) := by rw [← pow_mul, ← pow_add, mul_comm (l*(2*c+5)) R]

lemma block_poly (g c M u : ℕ) (hu : 1 ≤ u) :
    M*(2+g+u*(4*u+5+1))*(g + (4*u+5)*((g+2*u+2)*(2*c+5)) + 1) + (g+2*u+2) ≤
      (M*(g+12)*(g+1+9*(g+4)*(2*c+5)) + g+4)*u^4 := by
  have u2 : u ≤ u^2 := by nlinarith
  have u12 : 1 ≤ u^2 := by nlinarith
  have hb : 2+g+u*(4*u+5+1) ≤ (g+12)*u^2 := by nlinarith
  have hl : g+2*u+2 ≤ (g+4)*u := by nlinarith
  have hR : 4*u+5 ≤ 9*u := by omega
  have hH : g + (4*u+5)*((g+2*u+2)*(2*c+5)) + 1 ≤ (g+1+9*(g+4)*(2*c+5))*u^2 := by
    have : (4*u+5)*((g+2*u+2)*(2*c+5)) ≤ (9*u)*(((g+4)*u)*(2*c+5)) :=
      Nat.mul_le_mul hR (Nat.mul_le_mul_right _ hl)
    have e : (9*u)*(((g+4)*u)*(2*c+5)) = 9*(g+4)*(2*c+5)*u^2 := by ring
    nlinarith
  have := Nat.mul_le_mul (Nat.mul_le_mul_left M hb) hH
  have e : M*((g+12)*u^2)*((g+1+9*(g+4)*(2*c+5))*u^2) = M*(g+12)*(g+1+9*(g+4)*(2*c+5))*u^4 := by ring
  rw [e] at this
  have : g+2*u+2 ≤ (g+4)*u^4 := by
    have : u ≤ u^4 := by nlinarith
    nlinarith
  nlinarith

/-- Parameters for the block sieve: for long t and any block count
N ≥ t/(4(c+2)), the runs outnumber M·b and the large-prime cut fits. -/
lemma block_parameters (g c M K t : ℕ)
    (hK : ∀ u ≥ K, 8*(c+2)*(M*(g+12)*(g+1+9*(g+4)*(2*c+5)) + g+4)*u^4 ≤ 2^u)
    (ht : 2^(K+4) ≤ t) :
    ∃ u, t+1 ≤ 2^u ∧ 2^u ≤ 2*t ∧ ∀ N, t ≤ 4*(c+2)*N →
      g+2*u+2 ≤ N ∧ M*(2+g+u*(4*u+5+1)) ≤ N/(g + (4*u+5)*((g+2*u+2)*(2*c+5)) + 1) := by
  have t0 : t ≠ 0 := by have := Nat.one_le_two_pow (n := K+4); omega
  have jK : K+4 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by norm_num) ht
  have tu : t+1 ≤ 2^(Nat.log 2 t + 1) := Nat.lt_pow_succ_log_self (by norm_num) t
  have jt : 2^(Nat.log 2 t) ≤ t := Nat.pow_log_le_self 2 t0
  generalize Nat.log 2 t = j at jK tu jt
  refine ⟨j+1, tu, by rw [pow_succ]; omega, fun N hN => ?_⟩
  have pb := block_poly g c M (j+1) (by omega)
  have ku := hK (j+1) (by omega)
  rw [pow_succ 2 j, mul_assoc (8*(c+2))] at ku
  generalize M*(2+g+(j+1)*(4*(j+1)+5+1)) = B at pb ⊢
  generalize hY : g + (4*(j+1)+5)*((g+2*(j+1)+2)*(2*c+5)) + 1 = Y at pb ⊢
  generalize (M*(g+12)*(g+1+9*(g+4)*(2*c+5)) + g+4)*(j+1)^4 = P at pb ku
  have h8 : 8*(c+2)*P ≤ 8*(c+2)*N := by
    have h1 : 2^j*2 ≤ 2*t := by omega
    have h2 : 2*t ≤ 8*(c+2)*N := by nlinarith
    exact ku.trans (h1.trans h2)
  have hP : P ≤ N := Nat.le_of_mul_le_mul_left h8 (by omega)
  have := Nat.zero_le (B*Y)
  refine ⟨by linarith, ?_⟩
  have Y0 : 0 < Y := by omega
  rw [Nat.le_div_iff_mul_le Y0]; nlinarith

end Collatz.SieveProof
