import obstructions.observations.Magnification

namespace Collatz.Observation

def Separated (N D : Nat) :=
  ∀ d≤D, ∀ r : Nat, 3^d<2^r → (3*N+1)^d ≤ 2^r*N^d

theorem upper_power {x N t r : Nat} (px : 0<x) (pN : 0<N)
    (floor : ∀ i<t, N≤run x i)
    (b : (3*N+1)^odds x t≤2^r*N^odds x t) :
    2^t*run x t≤2^r*x := by
  have g := Nat.le_trans (up_bound x t N floor) (Nat.mul_le_mul_right _ b)
  have f := Nat.mul_le_mul_left (x*evP x t) g
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.mul_pos
    (evP_pos x t px) (odP_pos x t px)) (Nat.pow_pos pN : 0<N^odds x t))
  calc
    _ = 2^t*run x t*evP x t*odP x t*N^odds x t := by ac_rfl
    _ = x*evP x t*(upP x t*N^odds x t) := by rw [traj,Nat.mul_assoc (x*evP x t)]
    _ ≤ _ := f
    _ = _ := by ac_rfl

theorem local_bounds {x N D s : Nat} (px : 0<x) (pN : 0<N)
    (floor : ∀ i<s, N≤run x i) (sep : Separated N D) (u : odds x s≤D) :
    2^clock x s < 2*(2^x.log2*3^odds x s) ∧
    2^x.log2*3^odds x s < 2*2^clock x s := by
  have l := Nat.log2_self_le (Nat.ne_of_gt px)
  have h := Nat.lt_log2_self (n:=x)
  have z := run_pos x s px
  have v := Nat.log2_self_le (Nat.ne_of_gt z)
  have w := Nat.lt_log2_self (n:=run x s)
  constructor
  · rw [← Nat.mul_assoc,← Nat.pow_succ']
    apply Nat.lt_of_not_ge
    intro bad
    have e : x.log2+1 ≤ clock x s := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) bad
    obtain ⟨r,q⟩ := Nat.exists_eq_add_of_le e
    rw [q,Nat.pow_add] at bad
    have p := Nat.le_of_mul_le_mul_left bad (Nat.two_pow_pos _)
    have ne := Windows.distinct r (odds x s)
    have a : 3^odds x s<2^r ∨ odds x s=0 := by
      by_cases c : 0<odds x s
      · exact Or.inl (Nat.lt_of_le_of_ne p (Ne.symm (ne c)))
      omega
    have b : (3*N+1)^odds x s≤2^r*N^odds x s := by
      rcases a with a|a
      · exact sep _ u _ a
      rw [a,Nat.pow_zero,Nat.pow_zero,Nat.mul_one]
      exact Nat.two_pow_pos _
    have f := upper_power px pN floor b
    have g := Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos r)
    rw [← Nat.pow_add,Nat.add_comm,← q] at g
    unfold clock at g
    rw [Nat.pow_add] at g
    exact Nat.not_le_of_lt (Nat.lt_of_le_of_lt f g) (Nat.mul_le_mul_left _ v)
  obtain ⟨c,f,_⟩ := cycle_eq x s
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ l)
  rw [Nat.mul_comm x,← Nat.pow_succ']
  apply Nat.lt_of_le_of_lt (by omega : 3^odds x s*x≤2^s*run x s)
  unfold clock
  rw [← Nat.add_succ,Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_left w (Nat.two_pow_pos _)

theorem controlled {x N D t : Nat} (px : 0<x) (pN : 0<N)
    (floor : ∀ i<t, N≤run x i) (sep : Separated N D) (u : odds x t≤D) :
    Liftable x t := by
  apply (liftable_iff px).mpr
  have pair (i j : Nat) (l : i≤j) (b : j≤t) :
      edge x t j < 2*edge x t i ∧ edge x t i < 2*edge x t j := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le l
    have d := odds_add x (i+s) (t-(i+s))
    rw [Nat.add_sub_of_le b,odds_add x i s] at d
    have o := odds_le x t
    obtain ⟨p,q⟩ := local_bounds (run_pos x i px) pN
      (fun r h => by rw [← run_add]; exact floor _ (by omega)) sep
      (by omega : odds (run x i) s≤D)
    let C := 2^i*3^(t-odds x (i+s))
    have c : 0<C := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (by decide))
    have ej : edge x t (i+s) = C*2^clock (run x i) s := by
      unfold C edge clock
      rw [run_add,Nat.add_assoc,Nat.pow_add]; ac_rfl
    have ei : edge x t i = C*(2^(run x i).log2*3^odds (run x i) s) := by
      have m : t-odds x i=t-odds x (i+s)+odds (run x i) s := by rw [odds_add]; omega
      unfold C edge clock
      rw [m,Nat.pow_add,Nat.pow_add]; ac_rfl
    rw [ei,ej,Nat.mul_left_comm 2 C,Nat.mul_left_comm 2 C]
    exact ⟨Nat.mul_lt_mul_of_pos_left p c,Nat.mul_lt_mul_of_pos_left q c⟩
  intro i l j b
  rcases Nat.le_total i j with g|g
  · exact (pair i j g b).2
  exact (pair j i g l).1

set_option exponentiation.threshold 600 in
theorem concrete : Separated (2^16) 305 := by
  intro d u r l
  have h : d≤r := by
    have b := Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤3) d) (Nat.le_of_lt l)
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp b
  rcases Nat.lt_or_ge r 485 with a|a
  · exact Nat.le_of_not_gt (fun z => noPair_sound 485 _ r d pairs_485 a h l (Nat.le_of_lt z))
  have g : (3*2^16+1)^305≤2^485*(2^16)^305 := by decide +kernel
  obtain ⟨s,e⟩ := Nat.exists_eq_add_of_le u
  rw [e,Nat.pow_add,Nat.pow_add (2^16),← Nat.mul_assoc] at g
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) a))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.two_pow_pos 16) : 0<(2^16)^s)
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) s)) g

theorem counterexample {x : Nat} (px : 0<x) (bad : ¬ ReachesOne x)
    (i t : Nat) (u : odds (run x i) t≤305) : Liftable (run x i) t := by
  apply controlled (run_pos x i px) (Nat.two_pow_pos _) _ concrete u
  intro j _
  apply Nat.le_of_not_gt
  intro low
  exact bad (rewind _ i (rewind _ j
    (descentOK_sound _ _ small_65536 _ (run_pos _ j (run_pos x i px)) low)))

private theorem small_error (N d : Nat) (l : d≤N) :
    N*(3*N+1)^d ≤ (N+d)*3^d*N^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (ih (by omega)))
    calc
      _ = ((N+d)*(3*N+1))*(3^d*N^d) := by ac_rfl
      _ ≤ ((N+(d+1))*(3*N))*(3^d*N^d) := by
        apply Nat.mul_le_mul_right
        rw [← Nat.add_assoc N d 1,Nat.succ_mul (N+d),Nat.mul_succ]
        omega
      _ = _ := by ac_rfl

theorem separation (D : Nat) : ∃ N, 0<N ∧ Separated N D := by
  let N := D*3^D+1
  refine ⟨N,Nat.succ_pos _,fun d u r l => ?_⟩
  have v : d*3^d≤N := Nat.le_trans
    (Nat.mul_le_mul u (Nat.pow_le_pow_right (by decide) u)) (Nat.le_succ _)
  have f := small_error N d (Nat.le_trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) v)
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (D*3^D))
  apply Nat.le_trans f
  change _ ≤ N*_
  rw [← Nat.mul_assoc N, Nat.add_mul]
  have g := Nat.mul_le_mul_left N l
  rw [Nat.mul_succ] at g
  exact Nat.mul_le_mul_right _ (by omega)

theorem odd_window_iff {x : Nat} (px : 0<x) :
    (∀ D, ∃ B, ∀ i≥B, ∀ t, odds (run x i) t≤D → Liftable (run x i) t) ↔
      Escapes x := by
  constructor
  · intro h
    apply (eventually_liftable_iff px).mp
    intro t
    obtain ⟨B,hB⟩ := h t
    exact ⟨B,fun i l => hB i l t (odds_le ..)⟩
  intro esc D
  obtain ⟨N,p,s⟩ := separation D
  obtain ⟨B,f⟩ := esc.eventually N
  refine ⟨B,fun i l t u => controlled (run_pos x i px) p (fun j _ => ?_) s u⟩
  rw [← run_add]
  exact f _ (by omega)

end Collatz.Observation
