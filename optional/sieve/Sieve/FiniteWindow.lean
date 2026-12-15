import Sieve.Envelope
import Sieve.LocalEnvelope
import Sieve.WindowSize

namespace Collatz.FiniteWindow
open Windows WindowSize

variable {n k H i j d e p q x m L s t a b : Nat}

private theorem period (h : run x d = x) (pd : 0 < d)
    (v : Range.On x m) : ∃ i, i < d ∧ run x i = m := by
  obtain ⟨i,rfl⟩ := v
  refine ⟨i%d,Nat.mod_lt _ pd,?_⟩
  have z := run_add x (d*(i/d)) (i%d)
  rw [Nat.div_add_mod,run_cycle _ _ _ h] at z
  exact z.symm

private theorem fresh (pos : 0 < n) (fit : Fit n H) (span : 2*L ≤ H)
    (floor : ∀ i, i ≤ L → 1 < run n i)
    (lt : i < j) (endj : j ≤ L) : run n i ≠ run n j := by
  intro eq
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  rw [run_add] at eq
  have pr : 0 < r := by omega
  obtain ⟨u,v,c⟩ := Range.lap (run_pos n i pos) pr eq.symm
  obtain ⟨f,hf,lo⟩ := period eq.symm pr c.low
  obtain ⟨g,hg,hi⟩ := period eq.symm pr c.high
  have z (l : Nat) : run n (i+r+l) = run (run n i) l := by
    rw [run_add,run_add,← eq]
  have small : v ≤ 3*u := by
    apply Nat.le_of_not_gt
    intro rise
    have a1 : 3*run n (i+f) < run n (i+f+(r+g-f)) := by
      rw [show i+f+(r+g-f) = i+r+g by omega,z,run_add,lo,hi]
      exact rise
    have h := no_drop (j:=i+g) (e:=r+f-g) fit (by omega) (by omega) a1
    rw [show i+g+(r+f-g) = i+r+f by omega,z,run_add,lo,hi] at h
    omega
  have h := (Range.narrow c small).1
  have l := floor (i+f) (by omega)
  rw [run_add,lo,h] at l
  omega

private theorem same_word (h : ∀ t, t ≤ k → odds x t = odds n t) :
    Factors.block x k = Factors.block n k := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,l,_,d⟩ := Range.mismatch ne
  have a := h (i+1) l
  rw [odds_add,odds_add,h i (by omega)] at a
  simp only [odds,Nat.add_zero] at a
  exact d (Nat.add_left_cancel a)

private theorem high (h : p+1 ≤ odds x d) :
    3^p*(3*x) < 2^d*run x d := by
  obtain ⟨w,tr,len,wt⟩ := NearBudget.actual x d
  have g := Family.affine_trace (b:=1) rfl w tr
  have b := Family.positive w (by omega)
  rw [len,wt,Nat.one_mul] at g
  have l := Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0 < 3) h)
  rw [Nat.pow_succ,Nat.mul_assoc] at l
  omega

private theorem low_charge (x d m D : Nat) (floor : ∀ i, i < d → m ≤ run x i)
    (budget : (D+1)*d ≤ 3*m) (l : odds x d + 1 ≤ p) :
    Close D (3^p*x) (3*(2^d*run x d)) := by
  obtain ⟨w,tr,len,wt⟩ := NearBudget.actual x d
  have g := Family.affine_trace (b:=1) rfl w tr
  have b := Capacity.charge (m:=m) rfl w tr (by
    intro i bound
    rw [NearBudget.one]
    exact floor i (by rwa [← len]))
  rw [len,wt,Nat.one_mul] at g
  rw [len,wt] at b
  have z := Nat.le_trans (Nat.mul_le_mul_right _ budget)
    (Nat.le_trans b (Nat.mul_le_mul_right _ (odds_le x d)))
  have a : D*(2^d*run x d) ≤ (D+1)*(3^odds x d*x) := by
    by_cases pd : 0 < d
    · rw [Nat.mul_comm (D+1) d,Nat.mul_assoc] at z
      have u := Nat.le_of_mul_le_mul_left z pd
      rw [g,Nat.add_mul,Nat.one_mul] at u
      rw [g,Nat.mul_add,Nat.add_mul,Nat.one_mul]
      omega
    rw [show d = 0 by omega]
    simp [run,odds,Nat.add_mul]
  have u := Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0 < 3) l)
  rw [Nat.pow_succ',Nat.mul_assoc] at u
  unfold Close
  rw [Nat.mul_left_comm D]
  apply Nat.le_trans (Nat.mul_le_mul_left 3 a)
  rw [Nat.mul_left_comm 3]
  exact Nat.mul_le_mul_left _ u

/-- The low row of the first sample and the high row of the second. -/
private theorem reverse_bound (pos : 0 < n) (fit : Fit n H)
    (hi : i+d ≤ H) (hj : j+e ≤ H) (pe : 0 < e)
    (floor : ∀ t, t < d → m ≤ run n (i+t)) (budget : (2*e+1)*d ≤ 3*m)
    (lo : odds (run n i) d + 1 ≤ p) (up : q+1 ≤ odds (run n j) e) :
    q*d ≤ p*e := by
  have g := low_charge (run n i) d m (2*1*e)
    (fun t l => by rw [← run_add]; exact floor t l) (by simpa using budget) lo
  have c := NearReturn.repeat_close (Nat.le_refl 1) pe g
  unfold Close at c
  rw [Nat.one_mul,← run_add,Nat.mul_pow (3^p),← Nat.pow_mul] at c
  have u := high up
  rw [← run_add] at u
  have v := Nat.pow_le_pow_left (Nat.le_of_lt u) d
  rw [Nat.mul_pow (3^q),← Nat.pow_mul] at v
  have cross : (2^e*run n (j+e))^d * (run n i)^e ≤
      (3*run n j)^d * (3*(2^d*run n (i+d)))^e := by
    have r := Nat.mul_le_mul_left ((2^e)^d) (fit j i e d hj hi)
    rw [Nat.mul_pow (2^e),Nat.mul_left_comm 3 (2^d),Nat.mul_pow (2^d),
      Nat.pow_right_comm 2 d e]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans r (Nat.le_of_eq (by ac_rfl)))
  have cmp : 3^(q*d) ≤ 2*3^(p*e) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (run_pos n i pos) : 0 < (run n i)^e)
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos
      (Nat.mul_pos (by decide : 0 < 3) (run_pos n j pos)) : 0 < (3*run n j)^d)
    apply Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
      (Nat.mul_le_mul_right _ v) (Nat.le_trans cross (Nat.le_trans
      (Nat.mul_le_mul_left _ c) (Nat.le_of_eq (by ac_rfl)))))
  apply Nat.le_of_not_gt
  intro bad
  have l := Nat.pow_le_pow_right (by decide : 0 < 3) (show p*e+1 ≤ q*d from bad)
  rw [Nat.pow_succ] at l
  have z : 0 < 3^(p*e) := Nat.pow_pos (by decide)
  omega

private def Pair (n s k : Nat) :=
  ∃ i j d p, s ≤ i ∧ s ≤ j ∧ i+d ≤ s+2*k+1 ∧ j+d ≤ s+2*k+1 ∧
    0 < d ∧ d ≤ k ∧ p+1 ≤ odds (run n i) d ∧ odds (run n j) d + 1 ≤ p

private theorem sample (small : ∀ i, i ≤ k+1 → run n (s+i) < 2^k)
    (distinct : ∀ i j, i < j → j ≤ s+k+1 → run n i ≠ run n j) : Pair n s k := by
  let F := fun i t => odds (run n (s+i)) t
  have sep (i j : Nat) (a : i < j) (b : j ≤ k+1)
      (z : ∀ t, t ≤ k → F i t = F j t) : False :=
    Factors.distinct (small i (by omega)) (small j b)
      (distinct _ _ (by omega) (by omega)) (same_word z)
  obtain ⟨i,j,u,v,li,lj,uv,l,w⟩ := Envelope.imbalance F (fun _ => rfl) sep
  obtain ⟨d,r⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt uv)
  unfold F at w
  rw [r,odds_add,odds_add,← run_add,← run_add] at w
  exact ⟨s+i+u,s+j+u,d,odds (run n (s+j+u)) d + 1,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega,Nat.le_refl _⟩

private theorem conflict (pos : 0 < n) (fit : Fit n H)
    (first : Pair n s a) (second : Pair n t b)
    (ha : s+2*a+1 ≤ H) (hb : t+2*b+1 ≤ H)
    (order : ∀ i j, s ≤ i → i ≤ s+2*a+1 → t ≤ j → j ≤ t+2*b+1 →
      run n i ≤ 3*run n j)
    (floor : ∀ i, i ≤ s+2*a+1 → m ≤ run n i)
    (budget : (2*b+1)*a ≤ 3*m) : False := by
  obtain ⟨i,u,d,p,li,lu,hi,hu,pd,da,up,lo⟩ := first
  obtain ⟨v,j,e,q,lv,lj,hv,hj,pe,eb,top,bot⟩ := second
  have rev := reverse_bound pos fit (by omega : u+d ≤ H) (by omega : v+e ≤ H) pe
    (m:=m) (fun r l => floor _ (by omega))
    (Nat.le_trans (Nat.mul_le_mul (by omega) da) budget) lo top
  have f : odds (run n i) d * e < (odds (run n j) e + 1)*d + e := by
    apply LocalEnvelope.ordered (run_pos n j pos) pd pe
    intro x y h ph lx ly
    simp only [← run_add]
    refine ⟨?_,order _ _ (by omega) (by omega) (by omega) (by omega)⟩
    have test := root (r:=1) fit (by omega : 0 < h)
      (by rw [Nat.one_mul]; omega : i+x+1*h ≤ H) (by omega : j+y+h ≤ H)
    rw [Nat.one_mul,Nat.pow_one,Nat.pow_one,Nat.add_assoc i,Nat.add_assoc j] at test
    apply Nat.le_trans test
    apply Nat.le_of_eq
    rw [show (9:Nat) = 3*3 by decide]
    ac_rfl
  have l := Nat.mul_le_mul_right e up
  rw [Nat.add_mul,Nat.one_mul] at l
  have r := Nat.mul_le_mul_right d bot
  omega

private theorem forward_order (fit : Fit n H)
    (rise : ∃ i j, i ≤ j ∧ j ≤ H ∧ 3*run n i < run n j)
    (l : s ≤ t) (u : t ≤ H) : run n s ≤ 3*run n t := by
  obtain ⟨i,j,a,b,c⟩ := rise
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le a
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le l
  exact no_drop fit b u c

private theorem flat (pos : 0 < n) (fit : Fit n H)
    (span : 2*(4*k+10) ≤ H) (size : ∀ i, i ≤ 4*k+10 →
      (k+2)^2 ≤ run n i ∧ run n i < 2^(k+2)) : False := by
  have bound : 1 < (k+2)^2 := by
    rw [Nat.pow_two,Nat.add_mul,Nat.mul_add k]
    omega
  have distinct {i j : Nat} := fresh (i:=i) (j:=j) pos fit span
    (fun i l => Nat.lt_of_lt_of_le bound (size i l).1)
  have f : Pair n 0 (k+2) := sample (fun i l => (size _ (by omega)).2)
    (fun _ _ lt h => distinct lt (by omega))
  have g : Pair n (2*k+5) (k+2) := sample (fun i l => (size _ (by omega)).2)
    (fun _ _ lt h => distinct lt (by omega))
  have cost : (2*(k+2)+1)*(k+2) ≤ 3*(k+2)^2 := by
    rw [Nat.pow_two,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  by_cases rise : ∃ i j, i ≤ j ∧ j ≤ H ∧ 3*run n i < run n j
  · exact conflict pos fit f g (by omega) (by omega)
      (fun i j _ u l h => forward_order fit rise (by omega) (by omega))
      (fun i l => (size i (by omega)).1) cost
  apply conflict pos fit g f (by omega) (by omega) _
    (fun i l => (size i (by omega)).1) cost
  intro i j l u _ h
  exact Nat.le_of_not_gt (fun z => rise ⟨j,i,by omega,by omega,z⟩)

private theorem rows (small : x < 2^k) (l : i ≤ 3*k+3) :
    run x i < 2^(3*k+2) := by
  have rate : 3^(3*(k+1)) ≤ 2^(3*(k+1)+2*(k+1)) := by
    rw [← Nat.add_mul,Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have g := Factors.ahead small rate (show i ≤ 3*(k+1) by omega)
  rw [show k+2*(k+1) = 3*k+2 by omega] at g
  exact g

/-- Both sample regions lie inside the test window. -/
theorem exclude (big : 2 < n) (low : 2^(k-1) ≤ n) (small : n < 2^k)
    (horizon : 80*k ≤ H) : ¬ Fit n H := by
  intro fit
  have pos : 0 < n := by omega
  obtain ⟨hk,sz⟩ := sizes big low small horizon fit
  rcases sz with bounds | ⟨large,fl,cost⟩
  · exact flat (k:=k) pos fit (by omega) bounds
  have floor (i : Nat) (l : i ≤ H) : (k+2)^2 ≤ run n i := by
    have g : 3*(k+2)^2 ≤ n := by
      rw [Nat.pow_two,← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) cost
    exact Nat.le_of_mul_le_mul_left (Nat.le_trans g (fl i l)) (by decide)
  by_cases rise : ∃ i j, i ≤ j ∧ j ≤ H ∧ 3*run n i < run n j
  · have distinct (i j : Nat) (l : i < j) (u : j ≤ 21*k+21) : run n i ≠ run n j := by
      apply fresh pos fit (L:=21*k+21) (by omega) _ l u
      intro r h
      have z := floor r (by omega)
      rw [Nat.pow_two,Nat.add_mul,Nat.mul_add k] at z
      omega
    have f : Pair n 0 (3*k+2) := sample (fun i l => rows small (by omega))
      (fun i j l u => distinct i j l (by omega))
    have rate : 3^(6*(k+1)) ≤ 2^(6*(k+1)+4*(k+1)) := by
      rw [← Nat.add_mul,Nat.pow_mul,Nat.pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    have next := Factors.ahead small rate (show 6*k+6 ≤ 6*(k+1) by omega)
    rw [show k+4*(k+1) = 5*k+4 by omega] at next
    have g : Pair n (6*k+6) (15*k+14) := by
      apply sample _ (fun i j l u => distinct i j l (by omega))
      intro i l
      rw [run_add,show 15*k+14 = 3*(5*k+4)+2 by omega]
      exact rows next (by omega)
    apply conflict pos fit f g (by omega) (by omega) _
      (m:=(n+2)/3) _ (by omega)
    · intro i j _ u l h
      exact forward_order fit rise (by omega) (by omega)
    intro i l
    have z := fl i (by omega)
    omega
  apply flat (k:=k) pos fit (by omega)
  intro i l
  refine ⟨floor i (by omega),?_⟩
  have h : run n i ≤ 3*n := Nat.le_of_not_gt (fun z => rise ⟨0,i,by omega,by omega,z⟩)
  rw [Nat.pow_add]
  omega

private theorem bits (pos : 0 < n) (small : n < 2^k) :
    ∃ l, l ≤ k ∧ 2^(l-1) ≤ n ∧ n < 2^l := by
  induction k with
  | zero =>
    rw [Nat.pow_zero] at small
    omega
  | succ k ih =>
    by_cases h : n < 2^k
    · obtain ⟨l,u,g,v⟩ := ih h
      exact ⟨l,by omega,g,v⟩
    exact ⟨k+1,Nat.le_refl _,Nat.le_of_not_gt h,small⟩

theorem witness (big : 2 < n) (small : n < 2^k) (span : 80*k ≤ H) :
    ∃ i j d e, i+d ≤ H ∧ j+e ≤ H ∧
      (3*run n i)^e * (3*run n (j+e))^d <
        (run n (i+d))^e * (run n j)^d := by
  obtain ⟨l,u,g,v⟩ := bits (by omega : 0 < n) small
  apply Classical.byContradiction
  intro no
  apply exclude big g v (H:=H) (by omega)
  intro i j d e a b
  exact Nat.le_of_not_gt (fun z => no ⟨i,j,d,e,a,b,z⟩)

theorem large_start (pk : 1 ≤ k) (low : 9*(200000*k^2)^2 ≤ n) (small : n < 2^k) :
    ∃ i j d e, i+d ≤ 2048*k ∧ j+e ≤ 2048*k ∧
      (3*run n i)^e * (3*run n (j+e))^d <
        (run n (i+d))^e * (run n j)^d := by
  have g : 0 < (200000*k^2)^2 := Nat.pow_pos
    (Nat.mul_pos (by decide) (Nat.pow_pos pk))
  exact witness (by omega) small (by omega)

end Collatz.FiniteWindow
