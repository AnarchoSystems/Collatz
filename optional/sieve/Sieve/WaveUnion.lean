import Mathlib
import Collatz.WaveSupport

/-! Prime support of a complete interval of an odd run. -/
namespace Collatz.Waves
open Moving Finset

variable {x k m n p B R : ℕ}

def waveRad (y : ℕ) := ∏ p ∈ y.primeFactors, p

private def hits (x n p : ℕ) := (range (n+1)).filter fun i => p ∣ run x i

private def charge (n p h : ℕ) :=
  (if p ∣ 3^(h+1)-2^(h+1) then p else 1)^(n/(h+1))

private theorem repeat_cost (start : x+1=2^k*m) (hn : n≤k) (hp : 0<p) :
    p^(hits x n p).card ≤ p * ∏ h ∈ range n, charge n p h := by
  let S := (range (n+1)).filter fun h => h=n ∨ p ∣ 3^(h+1)-2^(h+1)
  have last : n ∈ S := by simp [S]
  let d := S.min' ⟨n,last⟩
  have hd : d ∈ S := S.min'_mem _
  have gap (i j : ℕ) (hi : i ∈ hits x n p) (hj : j ∈ hits x n p) (lt : i<j) :
      i/(d+1) ≠ j/(d+1) := by
    obtain ⟨a,u⟩ := mem_filter.mp hi
    obtain ⟨b,v⟩ := mem_filter.mp hj
    have bj := mem_range.mp b
    have g := shared_gap start lt (by omega : j≤k) u v
    have low : d ≤ j-i-1 := by
      apply S.min'_le
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr (by rwa [show j-i-1+1=j-i by omega])⟩
    intro eq
    have h := Nat.mod_add_div i (d+1)
    rw [eq] at h
    have h' := Nat.mod_add_div j (d+1)
    have := Nat.mod_lt j (by omega : 0<d+1)
    omega
  have count : (hits x n p).card ≤ n/(d+1)+1 := by
    rw [← card_range (n/(d+1)+1)]
    apply card_le_card_of_injOn (fun i => i/(d+1))
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1))))
    · intro i hi j hj eq
      rcases lt_trichotomy i j with l|e|l
      · exact (gap i j hi hj l eq).elim
      · exact e
      · exact (gap j i hj hi l eq.symm).elim
  have one (h : ℕ) (_ : h ∈ range n) : 1 ≤ charge n p h := by
    unfold charge
    split <;> exact Nat.pow_pos (by omega)
  apply (Nat.pow_le_pow_right hp count).trans
  rw [pow_succ']
  apply Nat.mul_le_mul_left
  obtain ⟨a,b⟩ := mem_filter.mp hd
  by_cases e : d=n
  · rw [e,Nat.div_eq_of_lt (by omega : n<n+1),pow_zero]
    exact one_le_prod one
  · have t := single_le_prod one (mem_range.mpr (by have := mem_range.mp a; omega : d<n))
    simpa [charge,b.resolve_left e] using t

private theorem charge_bound (R n h : ℕ) :
    ∏ p ∈ R.primeFactors, charge n p h ≤ 3^n := by
  let D := 3^(h+1)-2^(h+1)
  have pd : 0<D := Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by decide) (by omega))
  have sub : (R.primeFactors.filter fun p => p ∣ D) ⊆ D.primeFactors := by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp a).1,b,pd.ne'⟩
  have dv := (prod_dvd_prod_of_subset _ _ (fun p => p) sub).trans
    (Nat.prod_primeFactors_dvd D)
  rw [prod_filter] at dv
  unfold charge
  rw [prod_pow]
  calc
    _ ≤ (3^(h+1))^(n/(h+1)) := Nat.pow_le_pow_left
      ((Nat.le_of_dvd pd dv).trans (Nat.sub_le ..)) _
    _ ≤ 3^n := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)

/-- The extra cost of counting the same prime at several positions is
bounded independently of both the start and the covering support. -/
theorem wave_overlap (start : x+1=2^k*m) (px : 0<x) (hn : n≤k) (pr : 0<R)
    (cover : ∀ i≤n, Supported (run x i) R) :
    ∏ i ∈ range (n+1), waveRad (run x i) ≤ R * 3^(n*n) := by
  have decomp (i : ℕ) (hi : i ∈ range (n+1)) :
      waveRad (run x i) = ∏ p ∈ R.primeFactors, if p ∣ run x i then p else 1 := by
    have e : (run x i).primeFactors = R.primeFactors.filter (fun p => p ∣ run x i) := by
      ext p
      simp only [Nat.mem_primeFactors,mem_filter]
      constructor
      · rintro ⟨pp,dv,_⟩
        obtain ⟨a,ha⟩ := cover i (Nat.le_of_lt_succ (mem_range.mp hi))
        exact ⟨⟨pp,pp.dvd_of_dvd_pow (dv.trans ha),pr.ne'⟩,dv⟩
      · rintro ⟨⟨pp,_⟩,dv⟩
        exact ⟨pp,dv,(run_pos x i px).ne'⟩
    unfold waveRad
    rw [e,prod_filter]
  rw [prod_congr rfl decomp,prod_comm]
  calc
    _ ≤ ∏ p ∈ R.primeFactors, (p * ∏ h ∈ range n, charge n p h) := by
      apply prod_le_prod
      intro p hp
      rw [← prod_filter,prod_const]
      exact repeat_cost start hn (Nat.mem_primeFactors.mp hp).1.pos
    _ ≤ R * 3^(n*n) := by
      rw [prod_mul_distrib,prod_comm]
      apply Nat.mul_le_mul (Nat.le_of_dvd pr (Nat.prod_primeFactors_dvd R))
      exact (prod_le_prod (fun h _ => charge_bound R n h)).trans
        (by rw [prod_const,card_range,← pow_mul])

private theorem rad_pos (u : ℕ) : 0 < waveRad u :=
  prod_pos fun _ hp => (Nat.mem_primeFactors.mp hp).1.pos

private theorem adjacent (abc : Diophantine.ABC 1 B) (start : x+1=2^k*m)
    (px : 0<x) {i : ℕ} (hi : i<k) :
    x+1 ≤ 36*B*(waveRad (run x i)*waveRad (run x (i+1)))^2 := by
  let u := run x i
  let v := run x (i+1)
  have pu : 0<u := run_pos x i px
  have pv : 0<v := run_pos x (i+1) px
  have val : u+1=2^(k-i)*3^i*m := wave_value start hi.le
  have low : x+1 ≤ u+1 := by
    rw [val,start]
    apply Nat.mul_le_mul_right
    calc
      _ = 2^(k-i)*2^i := by rw [← pow_add,Nat.sub_add_cancel hi.le]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) i)
  have eq : 3*u+1=2*v := by
    have h : v+1=2^(k-(i+1))*3^(i+1)*m := wave_value start hi
    rw [show k-i=k-(i+1)+1 by omega,pow_succ] at val
    rw [pow_succ] at h
    nlinarith
  have dvd (y : ℕ) (py : 0<y) (le : y≤u+v) : y ∣ waveRad y ^ (u+v) :=
    (Nat.dvd_prod_primeFactors_pow_self py.ne').trans (Nat.pow_dvd_pow _ le)
  have dv : 3*u*1*(3*u+1) ∣ (6*(waveRad u*waveRad v))^(u+v) := by
    rw [eq,show 3*u*1*(2*v)=6*(u*v) by ring,mul_pow,mul_pow]
    exact Nat.mul_dvd_mul (by simpa using Nat.pow_dvd_pow 6 (show 1≤u+v by omega))
      (Nat.mul_dvd_mul (dvd u pu (by omega)) (dvd v pv (by omega)))
  have a := abc (3*u) 1 _ _ (by omega) (by decide)
    (Nat.mul_pos (by decide) (Nat.mul_pos (rad_pos u) (rad_pos v))) (by simp) dv
  rw [pow_one] at a
  calc
    x+1 ≤ 3*u+1 := by omega
    _ ≤ _ := a
    _ = 36*B*(waveRad u*waveRad v)^2 := by ring

/-- A bound for the union of prime supports, with no restriction on m. -/
theorem wave_union (abc : Diophantine.ABC 1 B) (start : x+1=2^k*m)
    (px : 0<x) (hn : n≤k) (pr : 0<R) (cover : ∀ i≤n, Supported (run x i) R) :
    (x+1)^n ≤ (36*B)^n * (R * 3^(n*n))^4 := by
  let f := fun i => waveRad (run x i)
  let A := ∏ i ∈ range (n+1), f i
  have left : ∏ i ∈ range n, f i ≤ A := by
    unfold A
    rw [prod_range_succ]
    exact Nat.le_mul_of_pos_right _ (rad_pos _)
  have right : ∏ i ∈ range n, f (i+1) ≤ A := by
    unfold A
    rw [prod_range_succ']
    exact Nat.le_mul_of_pos_right _ (rad_pos _)
  calc
    _ = ∏ _i ∈ range n, (x+1) := by rw [prod_const,card_range]
    _ ≤ ∏ i ∈ range n, (36*B*(f i*f (i+1))^2) := by
      exact prod_le_prod fun i hi => adjacent abc start px ((mem_range.mp hi).trans_le hn)
    _ ≤ (36*B)^n * (A*A)^2 := by
      rw [prod_mul_distrib,prod_const,card_range,prod_pow,prod_mul_distrib]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul left right) _)
    _ = (36*B)^n * A^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (wave_overlap start px hn pr cover) _)

/-- At height 36B·2^(8n+4l) the covering support has at least n·l
binary digits of growth. Take l=n for a quadratic exponent. -/
theorem wave_union_large {l : ℕ} (abc : Diophantine.ABC 1 B) (start : x+1=2^k*m)
    (px : 0<x) (hn : n≤k) (pr : 0<R) (cover : ∀ i≤n, Supported (run x i) R)
    (high : 36*B*2^(8*n+4*l) ≤ x+1) : 2^(n*l) ≤ R := by
  have pos : 0<B := by
    have := abc 1 1 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    norm_num at this
    omega
  have h := (Nat.pow_le_pow_left high n).trans (wave_union abc start px hn pr cover)
  rw [mul_pow] at h
  have h' := Nat.le_of_mul_le_mul_left h (by positivity)
  have cost : 3^(n*n) ≤ (2^2)^(n*n) := Nat.pow_le_pow_left (by decide) _
  apply (Nat.pow_le_pow_iff_left (by decide : 4≠0)).mp
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<((2^2)^(n*n))^4)
  calc
    _ = (2^(8*n+4*l))^n := by
      simp only [← pow_mul,← pow_add]
      congr 1
      ring
    _ ≤ _ := h'
    _ ≤ _ := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ cost) _

end Collatz.Waves
