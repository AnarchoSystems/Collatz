import Collatz.WaveSupport

namespace Collatz.Moving

variable {x c i j N R B : Nat}

/-- Select the odd inputs for c=0, or all positions for c=1.
The prime must avoid R and every other selected value of the window. -/
def Exclusive (c x N R i : Nat) :=
  ∃ p, Waves.IsPrime p ∧ p ∣ value c x i ∧ ¬ p ∣ R ∧
    ∀ j≤N, 0<kick c x j → j≠i → ¬ p ∣ value c x j

private theorem segment (lt : i<j) (pos : 0<kick c x i) (hc : c≤1) :
    ∃ a K, 0<K ∧ K≤3^(j-i) ∧ 3^a*value c x i+K=2^(j-i)*value c x j := by
  let y := run x i
  have p : 0<kick c y 0 := pos
  have h := ordered (show 0<j-i by omega) p
  simp only [offset, Nat.zero_mul, slope, odds, Nat.pow_zero, Nat.mul_one] at h
  refine ⟨odds y (j-i),offset c y (j-i),h,
    Nat.le_trans (Nat.le_add_right ..) (offset_size hc y _),?_⟩
  have v : value c y (j-i) = value c x j := by
    unfold value y
    rw [← run_add, Nat.add_sub_of_le (Nat.le_of_lt lt)]
  have e := affine c y (j-i)
  rw [v] at e
  exact e.symm

theorem window_gcd (lt : i<j) (pos : 0<kick c x i) (hc : c≤1) :
    (value c x i).gcd (value c x j) ≤ 3^(j-i) := by
  obtain ⟨a,K,pK,le,e⟩ := segment lt pos hc
  apply Nat.le_trans _ le
  apply Nat.le_of_dvd pK
  have u := Nat.dvd_trans (Nat.gcd_dvd_left (value c x i) (value c x j))
    (Nat.dvd_mul_left (value c x i) (3^a))
  have v := Nat.dvd_trans (Nat.gcd_dvd_right (value c x i) (value c x j))
    (Nat.dvd_mul_left (value c x j) (2^(j-i)))
  rw [← e] at v
  exact (Nat.dvd_add_right u).mp v

private def factor (c x i j : Nat) :=
  if j≠i ∧ 0<kick c x j then (value c x i).gcd (value c x j) else 1

private def shared (c x i : Nat) : Nat → Nat
  | 0 => 1
  | j+1 => shared c x i j * factor c x i j

private theorem shared_size (px : 0<x) (hc : c≤1) (hi : i≤N) (pos : 0<kick c x i)
    (t : Nat) (ht : t≤N+1) : 0<shared c x i t ∧ shared c x i t ≤ (3^N)^t := by
  induction t with
  | zero => exact ⟨Nat.zero_lt_one, Nat.le_refl _⟩
  | succ t ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    rw [shared,Nat.pow_succ]
    refine ⟨Nat.mul_pos a ?_,Nat.mul_le_mul b ?_⟩
    · unfold factor
      split
      · exact Nat.gcd_pos_of_pos_left _ (value_pos c px i)
      · decide
    · unfold factor
      split
      · rename_i h
        rcases Nat.lt_or_gt_of_ne h.1 with lt|lt
        · rw [Nat.gcd_comm]
          exact Nat.le_trans (window_gcd lt h.2 hc) (Nat.pow_le_pow_right (by decide) (by omega))
        · exact Nat.le_trans (window_gcd lt pos hc) (Nat.pow_le_pow_right (by decide) (by omega))
      · exact Nat.pow_pos (by decide)

private theorem factor_dvd (t : Nat) (hj : j<t) :
    factor c x i j ∣ shared c x i t := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [shared]
    by_cases h : j=t
    · rw [h]; exact Nat.dvd_mul_left ..
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right ..)

private theorem covered (px : 0<x) (no : ¬ Exclusive c x N R i) :
    Supported (value c x i) (R*shared c x i (N+1)) := by
  apply Waves.support_of_primes (value_pos c px i)
  intro p hp dv
  apply Classical.byContradiction
  intro miss
  apply no
  refine ⟨p,hp,dv,fun h => miss (Nat.dvd_trans h (Nat.dvd_mul_right ..)),?_⟩
  intro j hj pos ne d
  apply miss
  apply Nat.dvd_trans _ (Nat.dvd_mul_left ..)
  apply Nat.dvd_trans _ (factor_dvd (N+1) (by omega : j<N+1))
  rw [factor,ite_eq_left ⟨ne,pos⟩]
  exact Nat.dvd_gcd dv d

/-- Sufficient height for at most one exception in N+1 positions. -/
def exclusiveCost (B N R : Nat) :=
  let D := R*(3^N)^(N+1)
  2^N * (B * (6*D*3^N*D)^2)

/-- Even the excluded products may be chosen separately for the two
positions. Only their individual size bounds are shared. -/
theorem exclusive_pair {A C : Nat} (abc : Diophantine.ABC 1 B)
    (px : 0<x) (hc : c≤1) (lt : i<j) (hj : j≤N)
    (pi : 0<kick c x i) (pj : 0<kick c x j)
    (pa : 0<A) (pc : 0<C) (la : A≤R) (lc : C≤R)
    (high : exclusiveCost B N R < value c x 0) :
    Exclusive c x N A i ∨ Exclusive c x N C j := by
  apply Classical.byContradiction
  intro no
  obtain ⟨a,K,pK,le,e⟩ := segment lt pi hc
  obtain ⟨si,bi⟩ := shared_size px hc (by omega : i≤N) pi (N+1) (Nat.le_refl _)
  obtain ⟨sj,bj⟩ := shared_size px hc hj pj (N+1) (Nat.le_refl _)
  have bound := Diophantine.powers_supported abc (Nat.mul_pos pa si) (Nat.mul_pos pc sj)
    (covered px (fun h => no (.inl h))) (covered px (fun h => no (.inr h)))
    (value_pos c px i) pK e
  rw [Nat.pow_one,← e] at bound
  apply Nat.not_lt_of_ge _ high
  have low : value c x 0 ≤ 2^i*value c x i := by
    rw [affine]
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<3) (n:=odds x i)))
      (Nat.le_add_right ..)
  apply Nat.le_trans low
  apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0<3) (n:=a)))
  apply Nat.le_trans (Nat.le_add_right _ K)
  apply Nat.le_trans bound
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.mul_le_mul la bi))
      (Nat.le_trans le (Nat.pow_le_pow_right (by decide) (by omega))))
    (Nat.mul_le_mul lc bj)) _)

private theorem shared_power {p t : Nat} (a : value c x 0=p^t) (l : 0<j)
    (hj : j≤N) (pj : 0<kick c x j) (d : p ∣ value c x j) :
    ¬ Exclusive c x N R 0 := by
  rintro ⟨q,⟨hq,prime⟩,dv,_,miss⟩
  rw [a] at dv
  rcases prime _ (Nat.gcd_dvd_left q p) with e|e
  · have co : q.Coprime p := e
    have := (co.pow_right t).eq_one_of_dvd dv
    omega
  · have f := Nat.gcd_dvd_right q p
    rw [e] at f
    exact miss j hj pj (by omega) (Nat.dvd_trans f d)

/-- The first odd input can genuinely lack an exclusive prime, even
with R=1. For x=29^(8t+2), the fourth iterate is an odd multiple of 29. -/
theorem odd_exception (H : Nat) (len : 4≤N) :
    ∃ x>H, 0<kick 0 x 0 ∧ ¬ Exclusive 0 x N 1 0 := by
  let u := 29^(8*H+1)
  have size : H<u := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) (by omega : H≤8*H+1))
      (Nat.pow_le_pow_left (by decide) _))
  have residue : u%32=29 := by
    unfold u
    rw [Nat.pow_succ,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (29^8),
      show 29^8%32=1 by decide,Nat.one_pow]
  have eq := Nat.mod_add_div u 32
  let x := 29*u
  have a : run x 1 = (3*x+1)/2 := by
    change step x = _
    rw [step,ite_eq_right (by unfold x; omega)]
  have b : run x 2 = run x 1/2 := by
    change run x (1+1) = _
    rw [run_add]
    change step (run x 1) = _
    rw [step,ite_eq_left (by unfold x at *; omega)]
  have e : run x 3 = (3*run x 2+1)/2 := by
    change run x (2+1) = _
    rw [run_add]
    change step (run x 2) = _
    rw [step,ite_eq_right (by unfold x at *; omega)]
  have f : run x 4 = (3*run x 3+1)/2 := by
    change run x (3+1) = _
    rw [run_add]
    change step (run x 3) = _
    rw [step,ite_eq_right (by unfold x at *; omega)]
  refine ⟨x,by unfold x; omega,?_,?_⟩
  · simp [kick,run,x,show 29*u%2≠0 by omega]
  apply shared_power (p:=29) (t:=8*H+1+1) _ (by decide : 0<4) len
  · rw [kick,ite_eq_right (by unfold x at *; omega)]; decide
  · simp only [value,Nat.zero_add,Nat.one_mul,Nat.add_zero]
    exact ⟨54*(u/32)+49,by unfold x at *; omega⟩
  · simp [value,run,x,u,Nat.pow_succ']

/-- For the shifted values, two initial halvings already suffice:
2x+1=9^(H+1) and 2·run x 2+1 is a multiple of 3. -/
theorem shifted_exception (H : Nat) (len : 2≤N) :
    ∃ x>H, 0<kick 1 x 0 ∧ ¬ Exclusive 1 x N 1 0 := by
  let u := 9^H
  have size : H<u := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide) _)
  have residue : u%8=1 := by
    unfold u
    rw [Nat.pow_mod,show 9%8=1 by decide,Nat.one_pow]
  have eq := Nat.mod_add_div u 8
  let x := 36*(u/8)+4
  have a : run x 1 = x/2 := by
    change step x = _
    rw [step,ite_eq_left (by unfold x; omega)]
  have b : run x 2 = run x 1/2 := by
    change run x (1+1) = _
    rw [run_add]
    change step (run x 1) = _
    rw [step,ite_eq_left (by unfold x at *; omega)]
  refine ⟨x,by unfold x; omega,by simp [kick],?_⟩
  apply shared_power (p:=3) (t:=2*(H+1)) _ (by decide : 0<2) len
  · simp [kick]
  · unfold value
    exact ⟨6*(u/8)+1,by unfold x at *; omega⟩
  · rw [Nat.pow_mul,show 3^2=9 by decide,Nat.pow_succ']
    change 2*x+1=9*u
    unfold x
    omega

/-- Uniform in the choice of exclusions after the window is known. -/
theorem exclusive_escape (abc : Diophantine.ABC 1 B) (esc : Escapes x) (N R : Nat) :
    ∃ T, ∀ t≥T, ∀ c≤1, ∀ i j, i<j → j≤N →
      0<kick c (run x t) i → 0<kick c (run x t) j →
      ∀ A C, 0<A → 0<C → A≤R → C≤R →
      Exclusive c (run x t) N A i ∨ Exclusive c (run x t) N C j := by
  obtain ⟨T,h⟩ := esc.eventually (exclusiveCost B N R + 1)
  refine ⟨T,?_⟩
  intro t ht c hc i j lt hj pi pj A C pa pc la lc
  have large := h t ht
  apply exclusive_pair abc (by omega) hc lt hj pi pj pa pc la lc
  exact Nat.lt_of_lt_of_le large (Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos c)) (Nat.le_add_right ..))

end Collatz.Moving
