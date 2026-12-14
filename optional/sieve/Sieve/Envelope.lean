import Collatz.Tracking

namespace Collatz.Envelope
open Windows

variable {x n k i j d e p q X Y U V : Nat}

private def area (f : Nat → Nat) (k : Nat) :=
  ((List.range k).map (fun i => f (i+1))).sum

private theorem next (f : Nat → Nat) (k : Nat) :
    area f (k+1) = area f k + f (k+1) := by
  simp [area,List.range_succ]

private theorem compare_rows (f g : Nat → Nat) (z : f 0 = g 0)
    (h : ∀ i, i ≤ k → f i ≤ g i ∧ g i ≤ f i + 1) :
    area f k ≤ area g k ∧ area g k ≤ area f k + k ∧
    (area f k = area g k → ∀ i, i ≤ k → f i = g i) := by
  induction k with
  | zero =>
    refine ⟨Nat.le_refl _,Nat.le_refl _,?_⟩
    intro _ i l
    rw [show i = 0 by omega,z]
  | succ k ih =>
    obtain ⟨a,b,c⟩ := ih (fun i l => h i (by omega))
    have v := h (k+1) (Nat.le_refl _)
    rw [next,next]
    refine ⟨by omega,by omega,?_⟩
    intro w i l
    rcases Nat.eq_or_lt_of_le l with r | r
    · rw [r]; omega
    exact c (by omega) i (by omega)

private theorem equal_rows (f g : Nat → Nat) (z : f 0 = g 0)
    (h : ∀ i, i ≤ k → f i ≤ g i ∧ g i ≤ f i + 1)
    (r : area f k % (k+1) = area g k % (k+1)) :
    ∀ i, i ≤ k → f i = g i := by
  obtain ⟨a,b,c⟩ := compare_rows f g z h
  apply c
  have u := Nat.mod_add_div (area f k) (k+1)
  have v := Nat.mod_add_div (area g k) (k+1)
  rw [r] at u
  rcases Nat.lt_or_ge (area f k / (k+1)) (area g k / (k+1)) with l | l
  · have w := Nat.mul_le_mul_left (k+1) (show area f k / (k+1) + 1 ≤ area g k / (k+1) from l)
    rw [Nat.mul_succ] at w
    omega
  have w := Nat.mul_le_mul_left (k+1) l
  omega

/-- Among k+2 distinct rows of prefix counts, two rows differ by
at least two in their increments between the same pair of cuts. -/
theorem imbalance (F : Nat → Nat → Nat) (zero : ∀ i, F i 0 = 0)
    (sep : ∀ i j, i < j → j ≤ k+1 → (∀ t, t ≤ k → F i t = F j t) → False) :
    ∃ i j u v, i ≤ k+1 ∧ j ≤ k+1 ∧ u < v ∧ v ≤ k ∧
      F j v + F i u + 2 ≤ F i v + F j u := by
  apply Classical.byContradiction
  intro no
  have span (i j : Nat) (hi : i ≤ k+1) (hj : j ≤ k+1)
      (u v : Nat) (hu : u ≤ k) (hv : v ≤ k) :
      F i v + F j u ≤ F j v + F i u + 1 := by
    apply Nat.le_of_not_gt
    intro bad
    rcases Nat.lt_trichotomy u v with l | l | l
    · exact no ⟨i,j,u,v,hi,hj,l,hv,by omega⟩
    · rw [l] at bad; omega
    exact no ⟨j,i,v,u,hj,hi,l,hu,by omega⟩
  obtain ⟨i,j,l,b,r⟩ := pigeon k (fun i => area (F i) k % (k+1))
    (fun i _ => Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))
  have a : i ≤ k+1 := by omega
  apply sep i j l b
  by_cases order : ∀ t, t ≤ k → F i t ≤ F j t
  · apply equal_rows (F i) (F j) (by rw [zero,zero]) _ r
    intro t ht
    have w := span j i b a 0 t (Nat.zero_le _) ht
    rw [zero,zero] at w
    exact ⟨order t ht,by omega⟩
  have rev : ∀ t, t ≤ k → F j t ≤ F i t ∧ F i t ≤ F j t + 1 := by
    intro t ht
    have w := span i j a b 0 t (Nat.zero_le _) ht
    rw [zero,zero] at w
    refine ⟨?_,by omega⟩
    apply Nat.le_of_not_gt
    intro bad
    apply order
    intro s hs
    have := span i j a b t s ht hs
    omega
  intro t ht
  exact (equal_rows (F j) (F i) (by rw [zero,zero]) rev r.symm t ht).symm


private theorem same_word (h : ∀ t, t ≤ k → odds x t = odds n t) :
    Factors.block x k = Factors.block n k := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨i,l,_,d⟩ := Range.mismatch ne
  have a := h (i+1) l
  rw [odds_add,odds_add,h i (by omega)] at a
  simp only [odds,Nat.add_zero] at a
  exact d (Nat.add_left_cancel a)

/-- The two segments begin no earlier than k. -/
theorem segments (esc : Escapes n) (low : n < 2^k) (pk : 0 < k) :
    ∃ i j d p, k ≤ i ∧ k ≤ j ∧ 0 < d ∧ d ≤ 10*k ∧
      p+1 ≤ odds (run n i) d ∧ odds (run n j) d + 1 ≤ p := by
  have rate : 3^(12*k) ≤ 2^(12*k+9*k) := by
    rw [← Nat.add_mul,Nat.pow_mul,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have small (i : Nat) (l : i ≤ 10*k+1) : run n (k+i) < 2^(10*k) := by
    have u := Factors.ahead low rate (show k+i ≤ 12*k by omega)
    rw [show k+9*k = 10*k by omega] at u
    exact u
  let F := fun i t => odds (run n (k+i)) t
  have sep (i j : Nat) (a : i < j) (b : j ≤ 10*k+1)
      (z : ∀ t, t ≤ 10*k → F i t = F j t) : False :=
    Factors.distinct (small i (by omega)) (small j b)
      (esc _ _ (by omega)) (same_word z)
  obtain ⟨i,j,u,v,_,_,uv,l,w⟩ := imbalance F (fun _ => rfl) sep
  obtain ⟨d,r⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt uv)
  unfold F at w
  rw [r,odds_add,odds_add,← run_add,← run_add] at w
  exact ⟨k+i+u,k+j+u,d,odds (run n (k+j+u)) d + 1,
    by omega,by omega,by omega,by omega,by omega,Nat.le_refl _⟩

/-- Cross multiplication removes both the base and the prefactor of
a putative geometric envelope. The powers of two cancel as well. -/
def Cross (n : Nat) :=
  ∀ i j d e, (2^d * run n (i+d))^e * (run n j)^d ≤
    (3 * run n i)^e * (3 * (2^e * run n (j+e)))^d

private theorem high (h : p+1 ≤ odds x d) :
    3^p*(3*x) < 2^d*run x d := by
  obtain ⟨w,tr,len,wt⟩ := NearBudget.actual x d
  have g := Family.affine_trace (b:=1) rfl w tr
  have b := Family.positive w (by omega)
  rw [len,wt,Nat.one_mul] at g
  have l := Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0 < 3) h)
  rw [Nat.pow_succ,Nat.mul_assoc] at l
  omega

private theorem low_charge (x d m D : Nat) (floor : ∀ i, m ≤ run x i)
    (budget : (D+1)*d ≤ 3*m) (l : odds x d + 1 ≤ p) :
    Close D (3^p*x) (3*(2^d*run x d)) := by
  obtain ⟨w,tr,len,wt⟩ := NearBudget.actual x d
  have g := Family.affine_trace (b:=1) rfl w tr
  have b := Capacity.charge (m:=m) rfl w tr (by
    intro i _
    rw [NearBudget.one]
    exact floor i)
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


private def Witness (n k d p : Nat) :=
  0 < d ∧ d ≤ 10*k ∧
  (∃ i, 3^p*(3*run n i) < 2^d*run n (i+d)) ∧
  ∃ j, ∀ r, 0 < r → r ≤ 20*k →
    Close k ((3^p*run n j)^r) ((3*(2^d*run n (j+d)))^r)

private theorem sample (esc : Escapes n) (low : n < 2^k) (pk : 0 < k)
    (floor : ∀ i, k ≤ i → 200*k*k*k ≤ run n i) :
    ∃ d p, Witness n k d p := by
  obtain ⟨i,j,d,p,a,b,c,l,u,v⟩ := segments esc low pk
  refine ⟨d,p,c,l,⟨i,?_⟩,j,?_⟩
  · rw [run_add]
    exact high u
  intro r pr lr
  rw [run_add]
  apply NearReturn.repeat_close pk pr
  refine low_charge _ _ (200*k*k*k) _ ?_ ?_ v
  · intro s
    rw [← run_add]
    exact floor _ (by omega)
  have w : 2*k*r+1 ≤ 41*k*k := by
    have z := Nat.mul_le_mul_left (2*k) lr
    have h := Nat.mul_le_mul_left k (show 1 ≤ k by omega)
    rw [Nat.mul_one] at h
    rw [Nat.mul_left_comm (2*k) 20,Nat.mul_assoc 2 k k] at z
    rw [Nat.mul_assoc 41]
    omega
  apply Nat.le_trans (Nat.mul_le_mul w l)
  have eq : 41*k*k*(10*k) = 410*(k*k*k) := by
    rw [show (410:Nat) = 41*10 by decide]
    ac_rfl
  have eq2 : 3*(200*k*k*k) = 600*(k*k*k) := by
    rw [show (600:Nat) = 3*200 by decide]
    ac_rfl
  rw [eq,eq2]
  omega

private theorem comparison (pos : 0 < n) (cross : Cross n)
    (b : Witness n k e q) (pd : 0 < d) (l : d ≤ 20*k) (i : Nat) :
    Close k (3^(q*d) * (3*run n i)^e) ((2^d*run n (i+d))^e) := by
  obtain ⟨j,h⟩ := b.2.2.2
  have g := h d pd l
  unfold Close at g
  rw [Nat.mul_pow (3^q),← Nat.pow_mul] at g
  apply shrink _ (Nat.pow_pos (run_pos n j pos) : 0 < (run n j)^d)
  unfold Close
  calc
    _ = k * ((2^d * run n (i+d))^e * (run n j)^d) := by ac_rfl
    _ ≤ k * ((3 * run n i)^e * (3 * (2^e * run n (j+e)))^d) :=
      Nat.mul_le_mul_left k (cross i j d e)
    _ = (3*run n i)^e * (k * (3 * (2^e * run n (j+e)))^d) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ g
    _ = _ := by ac_rfl

private theorem slope_le {l : Nat} (pos : 0 < n) (cross : Cross n)
    (a : Witness n l d p) (b : Witness n k e q) (pk : 0 < k) (s : d ≤ 20*k) :
    p*e ≤ q*d := by
  obtain ⟨i,h⟩ := a.2.2.1
  have z := comparison pos cross b a.1 s i
  unfold Close at z
  have f := Nat.pow_lt_pow_left h (Nat.ne_of_gt b.1)
  rw [Nat.mul_pow,← Nat.pow_mul] at f
  apply Nat.le_of_not_gt
  intro bad
  have u := Nat.pow_le_pow_right (by decide : 0 < 3) (show q*d+1 ≤ p*e from bad)
  rw [Nat.pow_succ'] at u
  have w := Nat.mul_le_mul_right ((3*run n i)^e) u
  rw [Nat.mul_assoc] at w
  have v := Nat.mul_le_mul_right (3^(q*d)*(3*run n i)^e) (show k+1 ≤ k*3 by omega)
  rw [Nat.mul_assoc] at v
  exact Nat.not_lt_of_ge (Nat.le_trans z v)
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt w f) pk)


private theorem fixed_slope (pos : 0 < n) (cross : Cross n) (pk : 0 < k)
    (all : ∀ l, k ≤ l → ∃ e q, Witness n l e q) (a : Witness n k d p) (j : Nat) :
    ∃ e q, Witness n (k+j) e q ∧ p*e = q*d := by
  induction j with
  | zero => exact ⟨d,p,a,rfl⟩
  | succ j ih =>
    obtain ⟨e,q,b,h⟩ := ih
    obtain ⟨f,r,c⟩ := all (k+(j+1)) (by omega)
    have z := b.2.1
    have w := c.2.1
    have u := slope_le pos cross b c (by omega) (by omega)
    have v := slope_le pos cross c b (by omega) (by omega)
    have g : q*f = r*e := Nat.le_antisymm u v
    refine ⟨f,r,c,?_⟩
    apply Nat.eq_of_mul_eq_mul_left b.1
    calc
      _ = p*e*f := by ac_rfl
      _ = q*f*d := by rw [h]; ac_rfl
      _ = _ := by rw [g]; ac_rfl

private theorem close_contra (h : X < Y) (l : X < k) (p : 0 < e)
    (c : Close k (X^e) (Y^e)) : False := by
  have g : (k+1)*X < k*Y := by
    have u := Nat.mul_le_mul_left k (show X+1 ≤ Y from h)
    rw [Nat.mul_succ] at u
    rw [Nat.succ_mul]
    omega
  obtain ⟨s,a⟩ := Nat.exists_eq_add_of_le (show 1 ≤ e from p)
  unfold Close at c
  rw [a,Nat.add_comm 1,Nat.pow_succ',Nat.pow_succ',← Nat.mul_assoc,← Nat.mul_assoc] at c
  exact Nat.not_lt_of_ge c (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.le_of_lt h) s))
    (Nat.mul_lt_mul_of_pos_right g (Nat.pow_pos (by omega))))

/-- With a late cubic floor, no escaping shortcut orbit can satisfy
all the cross inequalities. -/
theorem cubic (pos : 0 < n) (esc : Escapes n)
    (floor : ∀ i, k ≤ i → 200*i*i*i ≤ run n i) : ¬ Cross n := by
  intro cross
  let K := k+n+1
  have pk : 0 < K := by unfold K; omega
  have all (l : Nat) (a : K ≤ l) : ∃ e q, Witness n l e q := by
    have b : n < l := by unfold K at a; omega
    apply sample esc (Nat.lt_trans b Nat.lt_two_pow_self) (by omega)
    intro i hi
    apply Nat.le_trans _ (floor i (by unfold K at a; omega))
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hi) hi
  obtain ⟨d,p,a⟩ := all K (Nat.le_refl _)
  obtain ⟨i,h⟩ := a.2.2.1
  let j := 3^p*(3*run n i)
  obtain ⟨e,q,b,r⟩ := fixed_slope pos cross pk all a j
  have v := a.2.1
  have c := comparison pos cross b a.1 (by omega) i
  rw [← r,Nat.pow_mul,← Nat.mul_pow] at c
  exact close_contra h (show j < K+j by omega) b.1 c


/-- The version without the common powers of two. -/
def Compatible (n : Nat) :=
  ∀ i j d e, (run n (i+d))^e * (run n j)^d ≤
    (3 * run n i)^e * (3 * run n (j+e))^d

private theorem scale (h : Compatible n) : Cross n := by
  intro i j d e
  have b := Nat.mul_le_mul_left ((2^d)^e) (h i j d e)
  rw [Nat.mul_pow (2^d),Nat.mul_left_comm 3 (2^e),Nat.mul_pow (2^e),
    Nat.pow_right_comm 2 e d]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans b (Nat.le_of_eq (by ac_rfl)))

private theorem doubling (pos : 0 < n) (esc : Escapes n) (h : Compatible n) :
    ∃ e, 0 < e ∧ ∀ i, 2 * run n i ≤ run n (i+e) := by
  have big : ∃ e, 18*n < run n e := by
    apply Classical.byContradiction
    intro no
    obtain ⟨i,j,l,_,r⟩ := pigeon (18*n) (run n) (fun i _ =>
      Nat.le_of_not_gt (fun b => no ⟨i,b⟩))
    exact esc i j l r
  obtain ⟨e,b⟩ := big
  have pe : 0 < e := by
    apply Nat.lt_of_not_ge
    intro l
    rw [show e = 0 by omega,run] at b
    omega
  refine ⟨e,pe,?_⟩
  intro i
  have z := h 0 i e e
  rw [Nat.zero_add,run,← Nat.mul_pow,← Nat.mul_pow] at z
  have w := (Nat.pow_le_pow_iff_left (Nat.ne_of_gt pe)).mp z
  have v := Nat.mul_le_mul_right (run n i) (Nat.le_of_lt b)
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 9) pos)
  calc
    _ = 18*n*run n i := by rw [show (18:Nat) = 9*2 by decide]; ac_rfl
    _ ≤ _ := Nat.le_trans v w
    _ = _ := by rw [show (9:Nat) = 3*3 by decide]; ac_rfl

private theorem fourth (l : 16 ≤ k) : k^4 ≤ 2^k := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
  induction s with
  | zero => decide
  | succ s ih =>
    rw [← Nat.add_assoc,Nat.pow_succ 2]
    apply Nat.le_trans _ (Nat.mul_le_mul_right 2 (ih (by omega)))
    have z := Nat.pow_le_pow_left (show 10*(16+s+1) ≤ 11*(16+s) by omega) 4
    rw [Nat.mul_pow,Nat.mul_pow] at z
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10^4)
    apply Nat.le_trans z
    rw [Nat.mul_comm _ 2,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)

private theorem floor_of_doubling (pos : 0 < n) (pe : 0 < e)
    (dbl : ∀ i, 2*run n i ≤ run n (i+e))
    (l : (16+200*(2*e)^3)*e ≤ i) : 200*i*i*i ≤ run n i := by
  have up (s r : Nat) : 2^r ≤ run n (s+e*r) := by
    induction r with
    | zero => exact run_pos n _ pos
    | succ r ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,Nat.pow_succ']
      exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (dbl _)
  let r := i/e
  have a : 16+200*(2*e)^3 ≤ r := (Nat.le_div_iff_mul_le pe).mpr l
  have z : i% e + e*r = i := Nat.mod_add_div i e
  have b : i ≤ 2*e*r := by
    have u := Nat.mod_lt i pe
    have v := Nat.mul_le_mul_left e (show 1 ≤ r by omega)
    rw [Nat.mul_one] at v
    rw [Nat.mul_assoc]
    omega
  have w := up (i%e) r
  rw [z] at w
  calc
    _ = 200*i^3 := by rw [Nat.pow_succ,Nat.pow_two]; ac_rfl
    _ ≤ 200*(2*e*r)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b 3)
    _ = 200*(2*e)^3*r^3 := by rw [Nat.mul_pow,Nat.mul_assoc]
    _ ≤ r*r^3 := Nat.mul_le_mul_right _ (by omega)
    _ = r^4 := by rw [Nat.pow_succ r 3,Nat.mul_comm]
    _ ≤ _ := Nat.le_trans (fourth (by omega)) w

theorem no_envelope (pos : 0 < n) (esc : Escapes n) : ¬ Compatible n := by
  intro h
  obtain ⟨e,pe,dbl⟩ := doubling pos esc h
  exact cubic pos esc (fun _ l => floor_of_doubling pos pe dbl l) (scale h)

theorem tail (pos : 0 < n) (esc : Escapes n) (t : Nat) :
    ¬ Compatible (run n t) := by
  apply no_envelope (run_pos n t pos)
  intro i j l
  rw [← run_add,← run_add]
  exact esc _ _ (by omega)


private theorem no_drop (pos : 0 < n) (h : Compatible n)
    (ret : run (run n i) e = run n i) (pe : 0 < e) (j d : Nat) :
    run n j ≤ 3*run n (j+d) := by
  apply Nat.le_of_not_gt
  intro bad
  let X := 3*run n (j+d)
  let Y := run n j
  let u := e*(X*3^d)
  have f := h i j u d
  have eq : run n (i+u) = run n i := by
    rw [run_add]
    exact run_cycle _ _ _ ret
  rw [eq,Nat.mul_pow 3 (run n i),Nat.mul_assoc,Nat.mul_left_comm (3^d)] at f
  have w : Y^u ≤ 3^d * X^u := Nat.le_of_mul_le_mul_left f (Nat.pow_pos (run_pos n i pos))
  have g : X*3^d ≤ u := Nat.le_mul_of_pos_left _ pe
  have b := Nat.le_trans (amplify X Y u bad) (Nat.mul_le_mul_left X w)
  rw [← Nat.mul_assoc] at b
  have px : 0 < X := Nat.mul_pos (by decide) (run_pos n _ pos)
  have := Nat.le_of_mul_le_mul_right b (Nat.pow_pos px)
  omega

/-- Repetition and compatibility force the trivial lap, with no
initial excursion outside it. -/
theorem classify (pos : 0 < n) (h : Compatible n) : n ≤ 2 := by
  have r : ∃ i j, i < j ∧ run n i = run n j := by
    apply Classical.byContradiction
    intro no
    exact no_envelope pos (fun i j l z => no ⟨i,j,l,z⟩) h
  obtain ⟨i,j,l,z⟩ := r
  obtain ⟨e,w⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt l)
  have pe : 0 < e := by omega
  have ret : run (run n i) e = run n i := by rw [← run_add,← w,z]
  obtain ⟨m,M,c⟩ := Range.lap (run_pos n i pos) pe ret
  obtain ⟨a,b⟩ := c.low
  have drop (s : Nat) : run n s ≤ 3*m := by
    have le : s ≤ i + (e*s+a) :=
      Nat.le_trans (Nat.le_mul_of_pos_left s pe) (by omega)
    obtain ⟨d,f⟩ := Nat.exists_eq_add_of_le le
    have p := no_drop pos h ret pe s d
    rw [← f,run_add,run_add,run_cycle _ _ _ ret,b] at p
    exact p
  obtain ⟨s,u⟩ := c.high
  have y := drop (i+s)
  rw [run_add,u] at y
  have v := (Range.narrow c y).1
  have a0 : n ≤ 3*m := drop 0
  have a1 := drop 1
  by_cases q : n = 3
  · rw [q,show run 3 1 = 5 by rfl] at a1
    omega
  omega

theorem trivial (pos : 0 < n) (small : n ≤ 2) : Compatible n := by
  have b (i : Nat) : run n i ≤ 2 := by
    rcases (show n = 1 ∨ n = 2 by omega) with u | u
    · rw [u]
      exact (run_one i).1
    rw [u]
    exact (run_one i).2
  intro i j d e
  have a := b (i+d)
  have v := b j
  have r := run_pos n i pos
  have z := run_pos n (j+e) pos
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)

theorem eventual (pos : 0 < n) :
    (ReachesOne n → ∃ t, Compatible (run n t)) ∧
    ((∃ t, Compatible (run n t)) → ReachesOne n) := by
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨t,e⟩ := hits n h
    exact ⟨t,trivial (run_pos n t pos) (by omega)⟩
  intro h
  obtain ⟨t,b⟩ := h
  have u := classify (run_pos n t pos) b
  have p := run_pos n t pos
  apply rewind n t
  rcases (show run n t = 1 ∨ run n t = 2 by omega) with e | e
  · rw [e]
    exact ReachesOne.one
  rw [e]
  exact ReachesOne.back ReachesOne.one

end Collatz.Envelope
