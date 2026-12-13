import Collatz.Waves

namespace Collatz.Waves

open Moving

variable {x k m i j p B R : Nat}

/-- All k odd steps, including the value at the end of the run.
The run need not be maximal. -/
theorem wave_value (start : x+1=2^k*m) (hj : j≤k) :
    run x j+1 = 2^(k-j)*3^j*m := by
  induction j with
  | zero => simp [run,start]
  | succ j ih =>
    have prev := ih (by omega)
    rw [show k-j = k-(j+1)+1 by omega,Nat.pow_succ',Nat.mul_assoc 2,
      Nat.mul_assoc 2] at prev
    have odd : run x j%2=1 := by omega
    rw [run_add]
    change step (run x j)+1 = _
    rw [step,ite_eq_right (by omega),Nat.pow_succ',Nat.mul_left_comm _ 3,Nat.mul_assoc 3]
    omega

/-- A common divisor at two positions divides the gap's power difference. -/
theorem shared_gap (start : x+1=2^k*m) (lt : i<j) (hj : j≤k)
    (a : p ∣ run x i) (b : p ∣ run x j) : p ∣ 3^(j-i)-2^(j-i) := by
  have eq : 2^(j-i)*(run x j+1)=3^(j-i)*(run x i+1) := by
    rw [wave_value start hj,wave_value start (by omega),
      ← Nat.mul_assoc,← Nat.mul_assoc,← Nat.pow_add,
      show j-i+(k-j)=k-i by omega,show 3^j=3^(j-i)*3^i by rw [← Nat.pow_add]; congr 1; omega]
    ac_rfl
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_one] at eq
  have f : p ∣ 2^(j-i)*run x j - 3^(j-i)*run x i :=
    Nat.dvd_sub (Nat.dvd_trans b (Nat.dvd_mul_left ..))
      (Nat.dvd_trans a (Nat.dvd_mul_left ..))
  rwa [show 3^(j-i)-2^(j-i)=2^(j-i)*run x j-3^(j-i)*run x i by omega]

/-- Elementary divisor formulation of primality for the Std build. -/
def IsPrime (p : Nat) := 1<p ∧ ∀ d, d ∣ p → d=1 ∨ d=p

theorem support_of_primes {y : Nat} (py : 0<y)
    (h : ∀ p, IsPrime p → p ∣ y → p ∣ R) : Supported y R := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases one : y=1
    · exact ⟨0,by simp [one]⟩
    by_cases prime : IsPrime y
    · exact ⟨1,by simpa using h y prime (Nat.dvd_refl _)⟩
    have splitY : ∃ d, d ∣ y ∧ d≠1 ∧ d≠y := by
      apply Classical.byContradiction
      intro no
      exact prime ⟨by omega,fun d hd => by
        by_cases e : d=1
        · exact .inl e
        exact .inr (Classical.byContradiction fun ne => no ⟨d,hd,e,ne⟩)⟩
    obtain ⟨d,hd,ne,lt⟩ := splitY
    have pd := Nat.pos_of_dvd_of_pos hd py
    have small := Nat.le_of_dvd py hd
    have eq := Nat.mul_div_cancel' hd
    have dv : y/d ∣ y := ⟨d,by rw [Nat.mul_comm,eq]⟩
    obtain ⟨u,hu⟩ := ih d (by omega) pd (fun p hp e => h p hp (Nat.dvd_trans e hd))
    obtain ⟨v,hv⟩ := ih (y/d) (Nat.div_lt_self py (by omega)) (Nat.div_pos small pd)
      (fun p hp e => h p hp (Nat.dvd_trans e dv))
    exact ⟨u+v,by rw [Nat.pow_add]; exact eq ▸ Nat.mul_dvd_mul hu hv⟩

/-- For every position the radical cost of the shifted value is at
most 6m. The power saving is uniform, including the even peak. -/
theorem wave_budget (abc : Diophantine.ABC 3 B) (start : x+1=2^k*m)
    (px : 0<x) (hj : j≤k) (pr : 0<R) (cover : Supported (run x j) R) :
    2^(k*3) ≤ B*(6*R)^4*m := by
  have pm : 0<m := Nat.pos_of_mul_pos_left (show 0<2^k*m by omega)
  let y := run x j
  have py : 0<y := run_pos x j px
  have eq : y+1=2^(k-j)*3^j*m := wave_value start hj
  have low : 2^k*m ≤ y+1 := by
    rw [eq]
    apply Nat.mul_le_mul_right
    calc
      _ = 2^(k-j)*2^j := by rw [← Nat.pow_add]; congr 1; omega
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j)
  obtain ⟨s,hs⟩ := cover
  let t := s+k+1
  have dv : y*1*(y+1) ∣ (6*R*m)^t := by
    rw [Nat.mul_one,eq,show 6*R*m = R*(2*3*m) by
      rw [show 6=2*3 by decide]; ac_rfl,Nat.mul_pow,Nat.mul_pow,Nat.mul_pow]
    apply Nat.mul_dvd_mul (Nat.dvd_trans hs (Nat.pow_dvd_pow _ (by unfold t; omega)))
    apply Nat.mul_dvd_mul
    · exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by unfold t; omega))
        (Nat.pow_dvd_pow _ (by unfold t; omega))
    · simpa using Nat.pow_dvd_pow m (show 1≤t by unfold t; omega)
  have bound := abc y 1 (6*R*m) t py (by decide)
    (Nat.mul_pos (Nat.mul_pos (by decide) pr) pm) (by simp) dv
  have h := Nat.le_trans (Nat.pow_le_pow_left low 3) bound
  rw [Nat.mul_pow,← Nat.pow_mul,Nat.mul_pow,show m^4 = m*m^3 by rw [Nat.pow_succ'],
    ← Nat.mul_assoc,← Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.pow_pos pm)

def gaps : Nat → Nat
  | 0 => 1
  | r+1 => gaps r * (3^(r+1)-2^(r+1))

theorem gaps_pos (r : Nat) : 0<gaps r := by
  induction r with
  | zero => exact Nat.zero_lt_one
  | succ r ih =>
    exact Nat.mul_pos ih (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left (by decide) (by omega)))

theorem gap_dvd {h r : Nat} (ph : 0<h) (le : h≤r) : 3^h-2^h ∣ gaps r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [gaps]
    by_cases eq : h=r+1
    · rw [eq]; exact Nat.dvd_mul_left ..
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right ..)

theorem gaps_bound (r : Nat) : gaps r ≤ 2^(r*(r+1)) := by
  induction r with
  | zero => exact Nat.le_refl 1
  | succ r ih =>
    rw [gaps,show (r+1)*(r+1+1)=r*(r+1)+2*(r+1) by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega,
      Nat.pow_add 2 (r*(r+1)),Nat.pow_mul 2 2]
    exact Nat.mul_le_mul ih (Nat.le_trans (Nat.sub_le ..)
      (Nat.pow_le_pow_left (by decide : 3≤2^2) _))

/-- A prime outside a prescribed set which also occurs nowhere else
within radius r of j. No restriction on the location of j in the wave. -/
theorem isolated_prime {r a b : Nat} (abc : Diophantine.ABC 3 B) (cb : B≤2^b)
    (start : x+1=2^k*m) (small : m≤2^k) (hj : j≤k)
    (pr : 0<R) (cap : R≤2^a) (room : b+4*(3+a+r*(r+1)) < 2*k) :
    ∃ p, IsPrime p ∧ p ∣ run x j ∧ ¬ p ∣ R ∧
      ∀ i≤k, i≠j → i≤j+r → j≤i+r → ¬ p ∣ run x i := by
  have pm : 0<m := Nat.pos_of_mul_pos_left (show 0<2^k*m by omega)
  have px : 0<x := by
    have := Nat.le_mul_of_pos_right (2^k) pm
    have := Nat.pow_lt_pow_right (by decide : 1<2) (show 0<k by omega)
    omega
  have miss : ¬ Supported (run x j) (R*gaps r) := by
    intro cov
    have bound := wave_budget abc start px hj (Nat.mul_pos pr (gaps_pos r)) cov
    have cost : 6*(R*gaps r) ≤ 2^(3+a+r*(r+1)) := by
      rw [Nat.add_assoc,Nat.pow_add,Nat.pow_add 2 a]
      exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul cap (gaps_bound r))
    have fin := Nat.le_trans bound (Nat.mul_le_mul (Nat.mul_le_mul cb
      (Nat.pow_le_pow_left cost 4)) small)
    rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add] at fin
    exact Nat.not_lt_of_ge fin (Nat.pow_lt_pow_right (by decide) (by omega))
  apply Classical.byContradiction
  intro no
  apply miss
  apply support_of_primes (run_pos x j px)
  intro p hp dj
  by_cases d : p ∣ R*gaps r
  · exact d
  exfalso
  apply no
  refine ⟨p,hp,dj,fun h => d (Nat.dvd_trans h (Nat.dvd_mul_right ..)),?_⟩
  intro i hi ne l u di
  apply d
  apply Nat.dvd_trans _ (Nat.dvd_mul_left ..)
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · exact Nat.dvd_trans (shared_gap start lt hj di dj) (gap_dvd (by omega) (by omega))
  · exact Nat.dvd_trans (shared_gap start lt hi dj di) (gap_dvd (by omega) (by omega))

theorem fresh_prime {b : Nat} (abc : Diophantine.ABC 3 B) (cb : B≤2^b)
    (start : x+1=2^k*m) (small : m≤2^k) (hj : j≤k)
    (room : b+4*(3+j*(j+1)) < 2*k) :
    ∃ p, IsPrime p ∧ p ∣ run x j ∧ ∀ i<j, ¬ p ∣ run x i := by
  obtain ⟨p,hp,d,_,e⟩ := isolated_prime (a := 0) (r := j) (R := 1)
    abc cb start small hj (by decide) (by decide) room
  exact ⟨p,hp,d,fun i hi => e i (by omega) (by omega) (by omega) (by omega)⟩

end Collatz.Waves
