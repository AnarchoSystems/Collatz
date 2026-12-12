import obstructions.neighbors.Horizon

namespace Collatz.NearReturn

theorem unit_after (x t : Nat) (o : 0 < odds x t) : run x t % 3 ≠ 0 := by
  induction t generalizing x with
  | zero => simp [odds] at o
  | succ t ih =>
    rw [odds] at o
    rw [run]
    by_cases h : x%2=0
    · exact ih _ (by omega)
    exact avoid_three _ _ (by unfold step; split <;> omega)

open Windows

theorem extend (x t k j : Nat) (l : j ≤ k) :
    ∃ z, odds (x+2^t*z) (t+k) = odds x t + j := by
  induction k generalizing j with
  | zero => exact ⟨0,by simp [show j=0 by omega]⟩
  | succ k ih =>
    obtain ⟨z,h⟩ := ih (min j k) (by omega)
    rw [← Nat.add_assoc]
    have w := Horizon.flip (x+2^t*z) (t+k)
    have v : odds (x+2^t*z) (t+k+1) =
        odds (x+2^t*z) (t+k) + run (x+2^t*z) (t+k)%2 := by
      rw [odds_add,odds,odds,Nat.add_zero]
    by_cases q : odds (x+2^t*z) (t+k+1)=odds x t+j
    · exact ⟨z,q⟩
    refine ⟨z+2^k,?_⟩
    rw [Nat.mul_add,← Nat.add_assoc,← Nat.pow_add]
    omega

theorem blocks (e j N : Nat) (l : j ≤ e) :
    ∃ x, ∀ i ≤ N, odds x (e*i) = j*i := by
  induction N with
  | zero => exact ⟨0,fun i h => by simp [show i=0 by omega,odds]⟩
  | succ N ih =>
    obtain ⟨x,h⟩ := ih
    obtain ⟨z,u⟩ := extend x (e*N) e j l
    refine ⟨x+2^(e*N)*z,fun i b => ?_⟩
    by_cases w : i ≤ N
    · obtain ⟨d,r⟩ := Nat.exists_eq_add_of_le (Nat.mul_le_mul_left e w)
      rw [r,Nat.pow_add,Nat.mul_assoc,Horizon.shift_odds,h i w]
    · rw [show i=N+1 by omega,Nat.mul_succ,Nat.mul_succ,u,h N (by omega)]

theorem repeat_close {A C B r : Nat} (b : 0 < B) (p : 0 < r)
    (h : Close (2*B*r) A C) : Close B (A^r) (C^r) := by
  let D := 2*B*r
  have aux (i : Nat) (u : i ≤ r) : D*C^i ≤ (D+2*i)*A^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have l : 2*i ≤ D := Nat.le_trans (Nat.mul_le_mul_left _ (by omega : i ≤ r))
        (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2*B))
      apply Nat.le_of_mul_le_mul_left _ (show 0<D by unfold D; exact Nat.mul_pos (by omega) p)
      rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc D (C^i),Nat.mul_left_comm D _ C]
      calc
        _ ≤ ((D+2*i)*A^i)*((D+1)*A) := Nat.mul_le_mul (ih (by omega)) h
        _ = ((D+2*i)*(D+1))*(A^i*A) := by ac_rfl
        _ ≤ (D*(D+2*(i+1)))*(A^i*A) := by
          apply Nat.mul_le_mul_right
          rw [Nat.mul_succ,Nat.mul_comm _ D,show D+2*(i+1)=D+2*i+2 by omega,
            Nat.mul_add D (D+2*i)]
          omega
        _ = _ := by ac_rfl
  have v := aux r (by omega)
  rw [show D+2*r=2*r*(B+1) by unfold D; rw [Nat.mul_succ,Nat.mul_right_comm 2 B],
    show D=2*r*B by unfold D; ac_rfl,Nat.mul_assoc (2*r),Nat.mul_assoc (2*r) (B+1)] at v
  exact Nat.le_of_mul_le_mul_left v (by omega)

theorem modular (q e j : Nat) (p : 0 < q) (l : j ≤ e) :
    ∃ x r, 0 < r ∧ r ≤ q+1 ∧ run x (e*r)%q=x%q ∧ odds x (e*r)=j*r := by
  obtain ⟨x,h⟩ := blocks e j (q+1) (by omega)
  obtain ⟨i,k,a,c,w⟩ := pigeon q (fun i => run x (e*i)%q)
    (fun i _ => Nat.le_of_lt (Nat.mod_lt _ p))
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt a)
  have f := h (i+r) c
  rw [Nat.mul_add,odds_add,h i (by omega),Nat.mul_add] at f
  have g : odds (run x (e*i)) (e*r)=j*r := by omega
  rw [Nat.mul_add,run_add] at w
  exact ⟨run x (e*i),r,by omega,by omega,w.symm,g⟩

theorem repeated {A C B r q : Nat} (b : 2 ≤ B) (a : 0<r) (c : r≤q+1)
    (u : A<C) (v : Close (2*B*(q+1)) A C) :
    A^r < C^r ∧ Close B (A^r) (C^r) := by
  refine ⟨Nat.pow_lt_pow_left u (by omega),repeat_close (by omega) (by omega) ?_⟩
  unfold Close at *
  have d := Nat.mul_le_mul_left (2*B) (show r ≤ q+1 by omega)
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le d
  rw [hz,Nat.add_mul,Nat.add_right_comm _ z,Nat.add_mul] at v
  have := Nat.mul_le_mul_left z (Nat.le_of_lt u)
  omega

theorem ratio_down (B q : Nat) (b : 2 ≤ B) :
    ∃ e j, 0<j ∧ j<e ∧ 3^j < 2^e ∧ Close (2*B*(q+1)) (3^j) (2^e) := by
  obtain ⟨e,j,u,v⟩ := ratio (2*B*(q+1))
  have l : j < e := by
    apply Nat.lt_of_not_ge
    intro w
    exact Nat.not_le_of_lt u (Nat.le_trans (Nat.pow_le_pow_right (by decide) w)
      (Nat.pow_le_pow_left (by decide : 2≤3) _))
  have jp : 0 < j := by
    cases j with
    | succ => omega
    | zero =>
      unfold Close at v
      rw [Nat.pow_zero,Nat.mul_one] at v
      have s : 2 ≤ 2^e := Nat.le_trans (by decide : 2 ≤ 2^1)
        (Nat.pow_le_pow_right (by decide) l)
      have := Nat.mul_le_mul_left (2*B*(q+1)) s
      rw [Nat.mul_succ (2*B) q] at *
      omega
  exact ⟨e,j,jp,l,u,v⟩

theorem segment (B q : Nat) (b : 2 ≤ B) (p : 0 < q) :
    ∃ x t, 0 < odds x t ∧ run x t % q = x % q ∧
      3^odds x t < 2^t ∧ Close B (3^odds x t) (2^t) := by
  obtain ⟨e,j,jp,l,u,v⟩ := ratio_down B q b
  obtain ⟨x,r,a,c,w,g⟩ := modular q e j p (by omega)
  refine ⟨x,e*r,?_,w,?_⟩
  · rw [g]; exact Nat.mul_pos jp a
  rw [g,Nat.pow_mul,Nat.pow_mul]
  exact repeated b a c u v

/-- Relative and congruence recurrence in every target basin. The integer
miss alone can exceed any selected multiple of the entire affine offset. -/
theorem near (m B q F N : Nat) (u : m%3 ≠ 0) (b : 2 ≤ B) (p : 0 < q) :
    ∃ x t c, let y := run x t
      y%3 ≠ 0 ∧ N < y ∧ y < x ∧ x%q = y%q ∧ B*x ≤ (B+1)*y ∧
      0<c ∧ 2^t*y = 3^odds x t*x + c ∧ F*c < x-y ∧ ∃ s, run y s=m := by
  obtain ⟨x,t,h,w,l,v⟩ := segment B q b p
  obtain ⟨c,e,a⟩ := cycle_eq x t
  let A := 3^odds x t
  let D := 2^t
  have pos : 0<A := Nat.pow_pos (by decide)
  obtain ⟨j,r,s,d⟩ := Progressions.reaches_target_late (run x t) (A*q) m
    (N+F*c+run x t+1) (Nat.mul_pos pos p) u
  let z := q*j
  have big : N+F*c+run x t < z := Nat.lt_of_lt_of_le r (Nat.le_mul_of_pos_left j p)
  have f : A*z+z ≤ D*z := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right z l
  have g : z ≤ A*z := Nat.le_mul_of_pos_left _ pos
  have eq : D*(run x t+A*z) = A*(x+D*z)+c := by
    rw [Nat.mul_add,Nat.mul_add A x,Nat.mul_left_comm D A]
    change D * run x t = A*x+c at e
    omega
  refine ⟨x+2^t*z,t,c,?_⟩
  dsimp only
  refine ⟨unit_after _ _ (by rw [Horizon.shift_odds]; exact h),?_⟩
  rw [affine,Horizon.shift_odds]
  change N < run x t + A*z ∧ run x t + A*z < x+D*z ∧ _
  refine ⟨by omega,by omega,?_,?_,a h,eq,?_,s,?_⟩
  · unfold z
    rw [Nat.mul_left_comm (2^t) q,Nat.mul_left_comm (3^_) q,
        Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,w]
  · apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_left_comm A B,Nat.mul_left_comm A (B+1)]
    have estimate := Nat.mul_le_mul_right (run x t+A*z) v
    rw [Nat.mul_assoc,Nat.mul_assoc (B+1),eq] at estimate
    rw [Nat.mul_add B _ c] at estimate
    exact Nat.le_trans (Nat.le_add_right ..) estimate
  · change F*c < x+D*z-(run x t+A*z)
    omega
  · rw [Nat.mul_assoc] at d
    exact d

theorem ratio_up (B q : Nat) (b : 2 ≤ B) :
    ∃ t o, 0<o ∧ o≤t ∧ 2^t < 3^o ∧ Close (2*B*(q+1)) (2^t) (3^o) := by
  obtain ⟨e,j,jp,l,u,v⟩ := ratio_down B q b
  have hp : 0 < 3^j := Nat.pow_pos (by decide)
  obtain ⟨i,_,lo,hi⟩ := crossing _ _ 2 1 hp u (by decide) (by decide)
  cases i with
  | zero => simp at lo
  | succ i =>
    simp only [Nat.pow_succ _ i,Nat.mul_one] at lo hi
    rw [Nat.mul_right_comm _ (3^j) 2,Nat.mul_right_comm _ (2^e) (3^j),
      Nat.mul_assoc,Nat.mul_assoc] at hi
    have d := Nat.le_of_mul_le_mul_right hi (Nat.mul_pos hp (Nat.lt_trans hp u))
    have pi : 0<i := by
      cases i with
      | zero =>
        simp only [Nat.pow_zero,Nat.one_mul] at lo
        unfold Close at v
        have w := Nat.mul_le_mul_left (2*B*(q+1)) lo
        rw [← Nat.mul_assoc] at w
        rw [Nat.add_mul,Nat.one_mul] at v
        have s : 2 ≤ 2*B*(q+1) := by rw [Nat.mul_succ]; omega
        have := Nat.mul_le_mul_right (3^j) s
        omega
      | succ => omega
    have lt := Nat.mul_lt_mul_of_pos_right l pi
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 1 ≤ e*i by omega)
    rw [Nat.add_comm] at ht
    refine ⟨t,j*i,Nat.mul_pos jp pi,by omega,?_,?_⟩
    · rw [← Nat.pow_mul,ht,Nat.pow_succ,← Nat.pow_mul] at d
      have := odd_pow (j*i)
      have s : 0<t := by have := Nat.mul_pos jp pi; omega
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le s
      rw [Nat.add_comm 1,Nat.pow_succ] at d ⊢
      omega
    · rw [← Nat.pow_mul 2,ht,Nat.pow_succ,← Nat.pow_mul,
        Nat.mul_right_comm _ 2 (2^e)] at lo
      have z := Nat.le_of_mul_le_mul_right lo (by decide)
      unfold Close at *
      apply Nat.le_of_mul_le_mul_right _ hp
      rw [Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ z) (Nat.le_trans
        (Nat.le_of_eq (by ac_rfl : _ = 2^t*(2*B*(q+1)*2^e)))
        (Nat.le_trans (Nat.mul_le_mul_left _ v) (Nat.le_of_eq (by ac_rfl))))

/-- The same phenomenon with an expanding slope, as on a mirror cycle. -/
theorem near_up (m B q F N : Nat) (u : m%3 ≠ 0) (b : 2 ≤ B) (p : 0 < q) :
    ∃ x t c, let y := run x t
      y%3 ≠ 0 ∧ N < x ∧ x < y ∧ x%q = y%q ∧ B*y ≤ (B+1)*x ∧
      0<c ∧ 2^t*y = 3^odds x t*x + c ∧ F*c < y-x ∧
      2^t < 3^odds x t ∧ ∃ s, run y s=m := by
  obtain ⟨e,o,op,l,h,k⟩ := ratio_up (B+1) q (by omega)
  obtain ⟨x,r,a,w,v,g⟩ := modular q e o p l
  let t := e*r
  let D := 2^t
  let A := 3^odds x t
  have cmp : D < A ∧ Close (B+1) D A := by
    unfold A D t
    rw [g,Nat.pow_mul,Nat.pow_mul]
    exact repeated (by omega) a w h k
  obtain ⟨lt,close⟩ := cmp
  unfold Close at close
  rw [Nat.succ_mul,Nat.succ_mul (B+1)] at close
  have margin : B*A+1 ≤ (B+1)*D := by rw [Nat.succ_mul] at *; omega
  obtain ⟨c,eqc,cc⟩ := cycle_eq x t
  have pd : 0<D := Nat.pow_pos (by decide)
  obtain ⟨j,rj,s,d⟩ := Progressions.reaches_target_late (run x t) (A*q) m
    (N+F*c+x+B*run x t+1) (Nat.mul_pos (by omega) p) u
  let z := q*j
  have big : N+F*c+x+B*run x t < z := Nat.lt_of_lt_of_le rj (Nat.le_mul_of_pos_left j p)
  have f : D*z+z ≤ A*z := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right z lt
  have dz : z ≤ D*z := Nat.le_mul_of_pos_left _ pd
  refine ⟨x+2^t*z,t,c,?_⟩
  dsimp only
  refine ⟨unit_after _ _ (by rw [Horizon.shift_odds]; unfold t; rw [g]; exact Nat.mul_pos op a),?_⟩
  rw [affine,Horizon.shift_odds]
  change N < x+D*z ∧ x+D*z < run x t+A*z ∧ _
  refine ⟨by omega,by omega,?_,?_,cc (by unfold t; rw [g]; exact Nat.mul_pos op a),
    ?_,?_,lt,s,?_⟩
  · unfold z
    rw [Nat.mul_left_comm (2^t) q,Nat.mul_left_comm (3^_) q,
        Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,v]
  · have mrg := Nat.mul_le_mul_right z margin
    rw [Nat.succ_mul,Nat.mul_assoc B,Nat.mul_assoc (B+1)] at mrg
    change B*(run x t+A*z) ≤ (B+1)*(x+D*z)
    rw [Nat.mul_add,Nat.mul_add (B+1)]
    omega
  · change D*(run x t+A*z) = A*(x+D*z)+c
    rw [Nat.mul_add,Nat.mul_add A x,Nat.mul_left_comm D A]
    change D * run x t = A*x+c at eqc
    omega
  · change F*c < run x t+A*z-(x+D*z)
    omega
  · rw [Nat.mul_assoc] at d
    exact d


/-- A finite list of prescribed directions along one orbit. Each marked
segment may be followed by an unmarked connecting stretch of s steps. -/
def Pattern (B q F N m : Nat) : List Bool → Nat → Prop
  | [], x => x=m
  | up::rest, x => ∃ t c s, let y := run x t
      x%q=y%q ∧ 0<c ∧ 2^t*y=3^odds x t*x+c ∧
      (if up then N<x ∧ x<y ∧ B*y≤(B+1)*x ∧ F*c<y-x ∧ 2^t<3^odds x t
       else N<y ∧ y<x ∧ B*x≤(B+1)*y ∧ F*c<x-y) ∧
      Pattern B q F N m rest (run y s)

theorem any_pattern (m B q F N : Nat) (u : m%3 ≠ 0) (b : 2 ≤ B) (p : 0 < q)
    (dirs : List Bool) : ∃ x, x%3 ≠ 0 ∧ Pattern B q F N m dirs x := by
  have split_mod (x y : Nat) (h : x%(3*q)=y%(3*q)) (l : y%3 ≠ 0) :
      x%3 ≠ 0 ∧ x%q=y%q := by
    have eq (d : Nat) (w : d ∣ 3*q) : x%d=y%d := by
      rw [← Nat.mod_mod_of_dvd x w,h,Nat.mod_mod_of_dvd _ w]
    exact ⟨by rwa [eq 3 (Nat.dvd_mul_right ..)],eq q (Nat.dvd_mul_left ..)⟩
  induction dirs with
  | nil => exact ⟨m,u,rfl⟩
  | cons up rest ih =>
    obtain ⟨z,unit,tail⟩ := ih
    cases up with
    | false =>
      obtain ⟨x,t,c,l,d,e,f,g,i,j,k,s,r⟩ := near z B (3*q) F N unit b (by omega)
      obtain ⟨a,w⟩ := split_mod _ _ f l
      refine ⟨x,a,t,c,s,w,i,j,⟨d,e,g,k⟩,?_⟩
      rw [r]; exact tail
    | true =>
      obtain ⟨x,t,c,l,d,e,f,g,i,j,k,h,s,r⟩ := near_up z B (3*q) F N unit b (by omega)
      obtain ⟨a,w⟩ := split_mod _ _ f l
      refine ⟨x,a,t,c,s,w,i,j,⟨d,e,g,k,h⟩,?_⟩
      rw [r]; exact tail

end Collatz.NearReturn
