import Collatz.NearBudget
import Collatz.Mirror

namespace Collatz.LocalEnvelope
open Family

variable {u v : List Bool} {X Z H L A B D : Nat}

/-- The two factors start at the same offset and have the same middle. -/
def Pair (u v : List Bool) :=
  ∃ a b w r s : List Bool, a.length = b.length ∧
    u = List.append a (List.cons true (List.append w (List.cons true r))) ∧
    v = List.append b (List.cons false (List.append w (List.cons false s)))

private def First (u v : List Bool) :=
  ∃ w r s : List Bool, u = List.append w (List.cons true r) ∧ v = List.append w (List.cons false s)

private theorem scan (len : u.length = v.length) (gap : count v + 1 ≤ count u) :
    Pair u v ∨ (count u = count v + 1 ∧ First u v) := by
  induction u generalizing v with
  | nil => simp [count] at gap
  | cons a u ih =>
    rcases v with _ | ⟨b,v⟩
    · simp at len
    simp only [List.length_cons,Nat.succ.injEq] at len
    rw [count,count] at gap
    have av : a.toNat ≤ 1 := by
      rcases (Bool.eq_false_or_eq_true a).symm with f | f
      · rw [f]; decide
      · rw [f]; decide
    by_cases h : count v + 1 ≤ count u
    · rcases ih len h with pair | rest
      · obtain ⟨i,j,w,r,s,l,e,f⟩ := pair
        exact Or.inl ⟨List.cons a i,List.cons b j,w,r,s,by simp [l],by rw [e]; rfl,by rw [f]; rfl⟩
      obtain ⟨c,w,r,s,e,f⟩ := rest
      by_cases same : a = b
      · rw [same]
        exact Or.inr ⟨by rw [count,count]; omega,List.cons b w,r,s,by rw [e]; rfl,by rw [f]; rfl⟩
      have ha : a = true := by
        rcases (Bool.eq_false_or_eq_true a).symm with i | i
        · rcases (Bool.eq_false_or_eq_true b).symm with j | j
          · exact False.elim (same (i.trans j.symm))
          rw [i,j] at gap
          simp at gap
          omega
        exact i
      have hb : b = false := by
        rcases (Bool.eq_false_or_eq_true b).symm with i | i
        · exact i
        exact False.elim (same (ha.trans i.symm))
      exact Or.inl ⟨List.nil,List.nil,w,r,s,rfl,by rw [ha,e]; rfl,by rw [hb,f]; rfl⟩
    have ha : a = true := by
      rcases (Bool.eq_false_or_eq_true a).symm with i | i
      · rw [i] at gap
        simp at gap
        omega
      exact i
    have hb : b = false := by
      rcases (Bool.eq_false_or_eq_true b).symm with i | i
      · exact i
      rw [i] at gap
      simp at gap
      omega
    exact Or.inr ⟨by rw [count,count]; omega,List.nil,u,v,by rw [ha]; rfl,by rw [hb]; rfl⟩

theorem extract (len : u.length = v.length) (gap : count v + 2 ≤ count u) :
    Pair u v := by
  rcases scan len (by omega) with p | p
  · exact p
  have := p.1
  omega

/-- The extra contribution C from the two outside odd steps is positive.
The shared correction B can vanish. -/
theorem endpoints {C : Nat} (pz : 0 < Z) (pc : 0 < C)
    (hi : D*H = 9*(A*X) + 6*B + C) (lo : D*L = A*Z + 2*B)
    (cross : H*Z ≤ 9*(L*X)) : Z < 3*X ∧ 3*L < H := by
  have z : Z < 3*X := by
    apply Nat.lt_of_not_ge
    intro bad
    have e := Nat.mul_le_mul_left D cross
    rw [← Nat.mul_assoc,Nat.mul_left_comm D 9,← Nat.mul_assoc D,hi,lo,
        Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_add] at e
    have eq : 9*(A*X)*Z = 9*(A*Z*X) := by ac_rfl
    have b := Nat.mul_le_mul_left (6*B) bad
    rw [show 6*B*(3*X) = 9*(2*B*X) by
      rw [show (6:Nat) = 3*2 by decide,show (9:Nat) = 3*3 by decide]
      ac_rfl] at b
    have := Nat.mul_pos pc pz
    omega
  refine ⟨z,?_⟩
  refine Nat.lt_of_mul_lt_mul_left (show D*(3*L) < D*H from ?_)
  rw [Nat.mul_left_comm,lo,hi]
  have v := Nat.mul_le_mul_left A (Nat.le_of_lt z)
  rw [Nat.mul_left_comm] at v
  omega

private theorem split_trace {b x y : Nat} (u : List Bool)
    (h : trace b x (List.append u v) y) :
    ∃ z, trace b x u z ∧ trace b z v y := by
  induction u generalizing x with
  | nil => exact ⟨x,rfl,h⟩
  | cons a u ih =>
    obtain ⟨z,i,j⟩ := ih h.2
    exact ⟨z,⟨h.1,i⟩,j⟩


/-- The comparison holds for every positive odd translation. -/
theorem traced {b : Nat} (odd : b%2 = 1) (pz : 0 < Z) (w : List Bool)
    (hi : trace b X (List.cons true (List.append w (List.cons true List.nil))) H)
    (lo : trace b Z (List.cons false (List.append w (List.cons false List.nil))) L)
    (cross : H*Z ≤ 9*(L*X)) : Z < 3*X ∧ 3*L < H := by
  obtain ⟨i,u,r⟩ := split_trace w hi.2
  obtain ⟨j,v,s⟩ := split_trace w lo.2
  have a := affine_trace odd w u
  have c := affine_trace odd w v
  have odd_step (x : Nat) (hx : x%2 = Bool.toNat true) :
      2*stepB b x = 3*x+b := by
    have e : x%2 = 1 := hx
    simp [stepB,e]
    omega
  have even_step (x : Nat) (hx : x%2 = Bool.toNat false) :
      2*stepB b x = x := by
    have e : x%2 = 0 := hx
    simp [stepB,e]
    omega
  have h : 2*H = 3*i+b := by rw [← show stepB b i = H from r.2]; exact odd_step i r.1
  have l : 2*L = j := by rw [← show stepB b j = L from s.2]; exact even_step j s.1
  have g := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n:=w.length)) (show 0 < b by omega)
  refine endpoints (A:=3^count w) (B:=b*Family.correction w) (D:=2*(2^w.length*2))
    (C:=3*(3^count w*b)+2*(2^w.length*b)) pz (by omega) ?_ ?_ cross
  · rw [Nat.mul_assoc,Nat.mul_assoc,h,Nat.mul_add,Nat.mul_left_comm (2^w.length) 3,
        a,Nat.mul_add 3,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm 2 3,
        Nat.mul_left_comm 2 (3^count w),odd_step X hi.1,Nat.mul_add (3^count w),
        Nat.mul_left_comm (3^count w) 3]
    omega
  rw [Nat.mul_assoc,Nat.mul_assoc,l,c,Nat.mul_add,Nat.mul_left_comm 2 (3^count w),
      even_step Z lo.1]


private theorem value {x y : Nat} (h : trace 1 x u y) : run x u.length = y := by
  induction u generalizing x with
  | nil => exact h
  | cons a u ih => exact ih h.2

private theorem factor {x y : Nat} {a w r : List Bool} {b : Bool}
    (h : trace 1 x (List.append a (List.cons b (List.append w (List.cons b r)))) y) :
    trace 1 (run x a.length) (List.cons b (List.append w (List.cons b List.nil)))
      (run x (a.length+(w.length+2))) := by
  obtain ⟨i,p,q⟩ := split_trace a h
  obtain ⟨j,s,t⟩ := split_trace w q.2
  rw [run_add,value p,show w.length+2 = 1+w.length+1 by omega,run_add,run_add]
  have e : run i 1 = stepB 1 i := rfl
  rw [e,value s]
  refine ⟨q.1,?_⟩
  have f (m : Nat) (l : List Bool) (z : trace 1 m l j) :
      trace 1 m (List.append l (List.cons b List.nil)) (run j 1) := by
    induction l generalizing m with
    | nil =>
      rw [show m = j from z]
      exact ⟨t.1,rfl⟩
    | cons c l ih => exact ⟨z.1,ih _ z.2⟩
  exact f _ _ s

variable {x z d e : Nat}

/-- A gap of two forces an aligned pair of subsegments. If that pair
passes the equal-length test its endpoints separate strictly. -/
theorem aligned (pz : 0 < z) (gap : odds z d + 2 ≤ odds x d) :
    ∃ i h, 2 ≤ h ∧ i+h ≤ d ∧
      (run x (i+h) * run z i ≤ 9*(run z (i+h) * run x i) →
        run z i < 3*run x i ∧ 3*run z (i+h) < run x (i+h)) := by
  obtain ⟨u,p,l,c⟩ := NearBudget.actual x d
  obtain ⟨v,q,m,f⟩ := NearBudget.actual z d
  obtain ⟨a,b,w,r,s,t,g,j⟩ := extract (u:=u) (v:=v) (by omega) (by omega)
  rw [g] at p l
  rw [j] at q
  have y := factor q
  rw [← t] at y
  refine ⟨a.length,w.length+2,by omega,?_,traced rfl (run_pos z _ pz) w (factor p) y⟩
  have size (a b : List Bool) : (List.append a b).length = a.length+b.length := List.length_append
  simp only [size,List.length_cons] at l
  omega


/-- Remove a prefix of the longer segment at each step. -/
theorem density_gap (pd : 0 < d) (pe : 0 < e)
    (bound : ∀ i j t, i+t ≤ d → j+t ≤ e →
      odds (run x i) t ≤ odds (run z j) t + 1) :
    odds x d * e < (odds z e + 1)*d + e := by
  have aux (n : Nat) (size : d+e ≤ n) : odds x d * e < (odds z e + 1)*d + e := by
    induction n generalizing x z d e with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_trichotomy d e with lt | eq | gt
      · obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
        have a : odds x d ≤ odds z d + 1 := bound 0 0 d (by omega) (by omega)
        have b := Nat.mul_le_mul_right d a
        have c := ih (x:=x) (z:=run z d) (d:=d) (e:=r) pd (by omega)
          (by
            intro i j t f g
            rw [← run_add]
            exact bound _ _ _ f (by omega)) (by omega)
        rw [h,odds_add,Nat.mul_add,Nat.add_mul,Nat.add_mul]
        rw [Nat.add_mul,Nat.one_mul] at b c
        omega
      · rw [eq]
        have a : odds x e ≤ odds z e + 1 := bound 0 0 e (by omega) (by omega)
        have := Nat.mul_le_mul_right e a
        omega
      obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt gt)
      have a : odds x e ≤ odds z e + 1 := bound 0 0 e (by omega) (by omega)
      have b := Nat.mul_le_mul_right e a
      have c := ih (x:=run x e) (z:=z) (d:=r) (e:=e) (by omega) pe
        (by
          intro i j t f g
          rw [← run_add]
          exact bound _ _ _ (by omega) g) (by omega)
      rw [h,odds_add,Nat.add_mul,Nat.mul_add]
      omega
  exact aux _ (Nat.le_refl _)

/-- Equal-length tests within two regions suffice to order their odd
densities strictly after allowing a single odd step on each side. -/
theorem ordered (pz : 0 < z) (pd : 0 < d) (pe : 0 < e)
    (test : ∀ i j h, 2 ≤ h → i+h ≤ d → j+h ≤ e →
      run x (i+h) * run z j ≤ 9*(run z (j+h) * run x i) ∧
      run x (i+h) ≤ 3*run z (j+h)) :
    odds x d * e < (odds z e + 1)*d + e := by
  apply density_gap pd pe
  intro i j t f g
  apply Nat.le_of_not_gt
  intro bad
  obtain ⟨a,h,l,r,p⟩ := aligned (run_pos z j pz) bad
  have b := test (i+a) (j+a) h l (by omega) (by omega)
  simp only [← run_add,Nat.add_assoc] at p b
  exact Nat.not_lt_of_ge b.2 (p b.1).2


/-- Nonempty tests on two positive translations and the obstruction
to using the same ordered comparison on the mirror. -/
theorem controls :
    (run 7 3 = 26 ∧ run 2 3 = 1 ∧ 26*2 ≤ 9*(1*7) ∧ 3*1 < 26) ∧
    (stepB 5 (stepB 5 (stepB 5 3)) = 22 ∧
      stepB 5 (stepB 5 (stepB 5 2)) = 2 ∧ 22*2 ≤ 9*(2*3) ∧ 3*2 < 22) ∧
    (Mirror.odds 1 2 = 2 ∧ Mirror.odds 4 2 = 0 ∧
      Mirror.run 1 2 = 1 ∧ Mirror.run 4 2 = 1 ∧ 1*4 ≤ 9*(1*1) ∧
      3*1 ≤ 4 ∧ 1 ≤ 3*1) := by
  decide

end Collatz.LocalEnvelope
