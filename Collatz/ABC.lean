import Std

/-! Conditional power-gap estimates. ABC is a hypothesis, never an axiom. -/
namespace Collatz.Diophantine

/-- abc with exponent 1+1/q: R is any positive multiple of the radical
of a·b·(a+b), expressed by a·b·(a+b) ∣ R^k. The positivity of R is
essential: with R=0 and k≥1 the divisibility holds trivially and the
conclusion fails, so without it the hypothesis would be refutable
(`ABC.zero_case` below records this). -/
def ABC (q B : Nat) : Prop :=
  ∀ a b R k : Nat, 0<a → 0<b → 0<R → a.Coprime b → a*b*(a+b) ∣ R^k →
    (a+b)^q ≤ B*R^(q+1)

/-- Cancel the gcd while retaining the saving from both prime powers. -/
theorem powers_supported {q B a t M K U A C : Nat} (abc : ABC q B)
    (pa : 0<A) (pc : 0<C) (ma : ∃ i, M ∣ A^i) (uc : ∃ j, U ∣ C^j)
    (pm : 0<M) (pk : 0<K) (h : 3^a*M + K = 2^t*U) :
    (2^t*U)^q ≤ B*(6*A*K*C)^(q+1) := by
  let X := 3^a*M
  let g := X.gcd K
  let x := X/g
  let y := K/g
  have px : 0<X := Nat.mul_pos (Nat.pow_pos (by decide)) pm
  have pg : 0<g := Nat.gcd_pos_of_pos_left K px
  have dx : g ∣ X := Nat.gcd_dvd_left ..
  have dy : g ∣ K := Nat.gcd_dvd_right ..
  have ex : g*x=X := Nat.mul_div_cancel' dx
  have ey : g*y=K := Nat.mul_div_cancel' dy
  have eq : g*(x+y)=2^t*U := by rw [Nat.mul_add,ex,ey]; exact h
  have l : 0<x := Nat.pos_of_mul_pos_left (show 0<g*x by rwa [ex])
  have r : 0<y := Nat.pos_of_mul_pos_left (show 0<g*y by rwa [ey])
  obtain ⟨i,hi⟩ := ma
  obtain ⟨j,hj⟩ := uc
  let k := a+t+i+j+1
  have u : x ∣ (3*A)^k := Nat.dvd_trans (Nat.div_dvd_of_dvd dx) (by
    rw [Nat.mul_pow]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by unfold k; omega))
      (Nat.dvd_trans hi (Nat.pow_dvd_pow _ (by unfold k; omega))))
  have v : y ∣ y^k := by simpa using Nat.pow_dvd_pow y (show 1≤k by unfold k; omega)
  have w : x+y ∣ (2*C)^k := Nat.dvd_trans (show x+y ∣ 2^t*U by
    rw [← eq]; exact Nat.dvd_mul_left ..) (by
    rw [Nat.mul_pow]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by unfold k; omega))
      (Nat.dvd_trans hj (Nat.pow_dvd_pow _ (by unfold k; omega))))
  have s := Nat.mul_dvd_mul (Nat.mul_dvd_mul u v) w
  rw [← Nat.mul_pow,← Nat.mul_pow] at s
  have pR : 0<3*A*y*(2*C) := Nat.mul_pos (Nat.mul_pos (by omega) r) (by omega)
  have bound := abc x y _ k l r pR (Nat.coprime_div_gcd_div_gcd pg) s
  rw [← eq,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right pg (by omega : q ≤ q+1)) bound)
  rw [Nat.mul_left_comm _ B,← Nat.mul_pow,show g*(3*A*y*(2*C))=6*A*K*C by
    rw [← ey]; rw [show (6:Nat)=3*2 by decide]; ac_rfl]
  exact Nat.le_refl _

/-- Cancel the gcd while retaining the saving from both prime powers. -/
theorem powers {q B a t M K U : Nat} (abc : ABC q B)
    (pm : 0<M) (pk : 0<K) (h : 3^a*M + K = 2^t*U) :
    (2^t*U)^q ≤ B*(6*M*K*U)^(q+1) := by
  have pU : 0<U := by
    apply Nat.pos_of_ne_zero; intro z; rw [z,Nat.mul_zero] at h; omega
  exact powers_supported abc pm pU ⟨1,by simp⟩ ⟨1,by simp⟩ pm pk h

/-- Sanity check on the hypothesis: the version without `0<R` is
refutable, so it must never be used as an input. -/
theorem ABC.zero_case (q B : Nat) :
    ¬ ∀ a b R k : Nat, 0<a → 0<b → a.Coprime b → a*b*(a+b) ∣ R^k →
      (a+b)^q ≤ B*R^(q+1) := by
  intro h
  have := h 1 1 0 1 (by decide) (by decide) (by decide) (by simp)
  simp at this

end Collatz.Diophantine
