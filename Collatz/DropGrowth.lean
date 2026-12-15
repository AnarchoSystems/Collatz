import Collatz.WideVisits

/-! Growth on nonrepeating trajectories with drops bounded by 31/10. -/
namespace Collatz.Range.Nineteen

variable {n m q s T : Nat}

/-- A distinct prefix above a floor must leave the strip. -/
theorem exit (large : 65536 ≤ m) (l : m ≤ 2^(19*q+6))
    (floor : ∀ i ≤ 242*2^q + 19*q, m ≤ run n i) (fresh : Fresh n (242*2^q+1)) :
    ∃ i ≤ 242*2^q + 19*q, 78*m < 25*run n i := by
  apply Classical.byContradiction
  intro no
  have cap (i : Nat) (u : i ≤ 242*2^q + 19*q) : 25*run n i ≤ 78*m :=
    Nat.le_of_not_gt fun a => no ⟨i,u,a⟩
  have p := Nat.two_pow_pos q
  have bin (i : Nat) (a : i ≤ 242*2^q) :=
    bin_bound (by omega : 0<m) (floor i (by omega)) (cap i (by omega))
  obtain ⟨i,j,a,d,e⟩ := pigeon (242*2^q-1) (fun i => label m (run n i) q) (by
    intro i u
    have := bin i (by omega)
    have := bits_lt m (run n i) q
    unfold label
    omega)
  apply fresh i j a (by omega)
  have f (i : Nat) (a : i ≤ 242*2^q) (k : Nat) (b : k ≤ 19*q) : m ≤ run (run n i) k := by rw [← run_add]; exact floor _ (by omega)
  have none (i : Nat) (u : i ≤ 242*2^q) (k : Nat) (b : k < 19*q) :
      spike m (run n i) k = false := by
    have z := cap (i+k+1) (by omega)
    rw [run_add] at z
    change 25*step (run n (i+k)) ≤ 78*m at z
    simp [spike,← run_add,Nat.not_lt.mpr z]
  unfold label at e
  have k := congrArg (·%242) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bin i (by omega)),
    Nat.mod_eq_of_lt (bin j (by omega))] at k
  rw [k] at e
  have marks := Nat.eq_of_mul_eq_mul_left (by decide : 0<242) (Nat.add_left_cancel e)
  obtain ⟨u,b⟩ := nearby (floor i (by omega)) (floor j (by omega)) (by omega) k
  obtain ⟨v,c⟩ := nearby (floor j (by omega)) (floor i (by omega)) (by omega) k.symm
  have z := local_recover large (f i (by omega)) (f j (by omega)) ⟨u,v⟩ marks (fun t h =>
    (none i (by omega) t h).trans (none j (by omega) t h).symm)
  rw [Nat.pow_add] at l
  rcases Nat.lt_trichotomy (run n i) (run n j) with w|w|w
  · have := Nat.le_of_dvd (by omega : 0<run n j-run n i) (Factors.divides (Nat.le_of_lt w) z)
    omega
  · exact w
  have := Nat.le_of_dvd (by omega : 0<run n i-run n j) (Factors.divides (Nat.le_of_lt w) z.symm)
  omega

def Mild (n : Nat) := ∀ i j, i ≤ j → 10*run n i ≤ 31*run n j

def MildTo (n T : Nat) := ∀ i j, i ≤ j → j ≤ T → 10*run n i ≤ 31*run n j

def budget (q : Nat) := 242*2^q + 19*q

theorem double_floor (fresh : Fresh n (T+1)) (drop : MildTo n T) (large : 65536 ≤ m)
    (l : 2*m ≤ 2^(19*q+6)) (floor : ∀ i ≥ s, i ≤ T → m ≤ run n i) :
    ∀ i ≥ s+155*budget q, i ≤ T → 2*m ≤ run n i := by
  suffices aux : ∀ r i, s+r*budget q ≤ i → i ≤ T →
      min (310*m) ((155+r)*m) ≤ 155*run n i by
    intro i hi endpt
    have := aux 155 i hi endpt
    omega
  intro r
  induction r with
  | zero =>
    intro i hi endpt
    simp only [Nat.zero_mul,Nat.add_zero] at hi
    have := floor i hi endpt
    omega
  | succ r ih =>
    intro i hi endpt
    rw [Nat.succ_mul] at hi
    let t := s+r*budget q
    let b := min (2*m) (((155+r)*m+154)/155)
    have f (i : Nat) (a : i ≤ 242*2^q+19*q) : b ≤ run (run n t) i := by
      rw [← run_add]
      have := ih (t+i) (by unfold t; omega) (by unfold t; unfold budget at *; omega)
      unfold b
      omega
    have z : 155*m ≤ (155+r)*m := Nat.mul_le_mul_right m (by omega)
    obtain ⟨j,h,w⟩ := exit (show 65536 ≤ b by unfold b; omega)
      (show b ≤ 2^(19*q+6) by unfold b; omega) f (by
        intro u v a b
        rw [← run_add,← run_add]
        exact fresh _ _ (by omega) (by unfold t; unfold budget at *; omega))
    rw [← run_add] at w
    have v := drop (t+j) i (by unfold t; unfold budget at *; omega) endpt
    rw [show 155+r.succ = (155+r)+1 by omega,Nat.succ_mul (155+r) m]
    unfold b at w
    omega

theorem climb (fresh : Fresh n (T+1)) (drop : MildTo n T)
    (floor : ∀ i ≥ s, i ≤ T → 2^(19*q+16) ≤ run n i) :
    ∀ i ≥ s+3000000*2^q, i ≤ T → 2^(19*(q+1)+16) ≤ run n i := by
  have aux (r : Nat) (u : r ≤ 19) :
      ∀ i ≥ s+r*(155*budget (q+2)), i ≤ T → 2^(19*q+16+r) ≤ run n i := by
    induction r with
    | zero => simpa using floor
    | succ r ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      simp only [← Nat.add_assoc,Nat.pow_succ _ (19*q+16+r)]
      have large : 2^16 ≤ 2^(19*q+16+r) := Nat.pow_le_pow_right (by decide) (by omega)
      have room : 2*2^(19*q+16+r) ≤ 2^(19*(q+2)+6) := by
        rw [Nat.mul_comm,← Nat.pow_succ]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.mul_comm _ 2]
      exact double_floor fresh drop large room (ih (by omega))
  intro i hi endpt
  rw [show 19*(q+1)+16 = 19*q+16+19 by omega]
  apply aux 19 (by decide) i _ endpt
  have := Nat.lt_two_pow_self (n:=q)
  unfold budget
  rw [Nat.pow_add]
  omega

theorem finite_growth (fresh : Fresh n (T+1)) (drop : MildTo n T)
    (base : ∀ i ≤ T, 65536 ≤ run n i) (q : Nat) :
    ∀ i ≥ 3000000*(2^q-1), i ≤ T → 2^(19*q+16) ≤ run n i := by
  induction q with
  | zero =>
    intro i _ hi
    exact base i hi
  | succ q ih =>
    intro i hi endpt
    apply climb fresh drop ih i _ endpt
    rw [Nat.pow_succ] at hi
    have := Nat.two_pow_pos q
    omega

theorem growth (esc : Escapes n) (drop : Mild n) (q i : Nat)
    (hi : 3000000*(2^q-1) ≤ i) : 2^(19*q+16) ≤ run n i := by
  apply finite_growth (T:=i) (fun a b l _ => esc a b l) (fun a b l _ => drop a b l)
    _ q i hi (Nat.le_refl _)
  intro i _
  have p : 0 < run n i := Nat.lt_of_lt_of_le (by decide : 0<8) (esc.high i)
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨j,e⟩ := hits _ (descentOK_sound _ _ small_65536 _ p low)
  apply esc.tail i j (j+2) (by omega)
  rw [run_add,e]
  rfl

theorem dichotomy (esc : Escapes n) :
    (∀ s, ∃ i j, s ≤ i ∧ i ≤ j ∧ 31*run n j < 10*run n i) ∨
    ∃ s, ∀ q i, 3000000*(2^q-1) ≤ i → 2^(19*q+16) ≤ run n (s+i) := by
  by_cases a : ∃ s, Mild (run n s)
  · obtain ⟨s,h⟩ := a
    right
    refine ⟨s,fun q i u => ?_⟩
    rw [run_add]
    exact growth (esc.tail s) h q i u
  left
  intro s
  apply Classical.byContradiction
  intro no
  apply a
  refine ⟨s,fun i j l => ?_⟩
  rw [← run_add,← run_add]
  exact Nat.le_of_not_gt fun h => no ⟨s+i,s+j,by omega,by omega,h⟩

end Collatz.Range.Nineteen
