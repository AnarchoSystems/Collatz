import obstructions.ternary.Competitors

namespace Collatz.Maximal
open Family

theorem laps5 (n : Nat) :
    Mirror.run 5 (3*n)=5 ∧ Mirror.odds 5 (3*n)=2*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ,Mirror.run_add,Mirror.odds_add,ih.1,ih.2,
      Mirror.cycle_5,show Mirror.odds 5 3=2 by rfl,Nat.mul_succ]
    exact ⟨rfl,rfl⟩

theorem phase {t : Nat} (h : Mirror.run 5 t=5) :
    ∃ n, t=3*n ∧ Mirror.odds 5 t=2*n := by
  have e := Nat.div_add_mod t 3
  have m : Mirror.run 5 (t%3)=5 := by
    have := h
    conv at this => lhs; arg 2; rw [← e]
    rwa [Mirror.run_add,(laps5 _).1] at this
  have z : t%3=0 := by
    rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with p|p|p
    · exact p
    · rw [p] at m; contradiction
    rw [p] at m; contradiction
  exact ⟨t/3,by omega,by simpa only [show 3*(t/3)=t by omega] using (laps5 (t/3)).2⟩

/-- Two consecutive odd inputs to an ancestor path of 5 cannot both
be 5. Their undivided factors multiply to at least 8. -/
theorem pairs5 {x t : Nat} (h : Mirror.run x t=5) (n : Nat) :
    (Mirror.odds x t=2*n → 8^n*x ≤ 2^t*5) ∧
    (Mirror.odds x t=2*n+1 → 8^n*(14*x) ≤ 2^t*25) := by
  induction t generalizing x n with
  | zero =>
    change x=5 at h
    subst x
    simp only [Mirror.odds]
    constructor
    · intro e; rw [show n=0 by omega]; decide
    omega
  | succ t ih =>
    by_cases c : x=5
    · subst x
      obtain ⟨m,l,r⟩ := phase h
      rw [r]
      constructor
      · intro w
        rw [l,Nat.pow_mul,show n=m by omega]
        exact Nat.le_refl _
      omega
    have p : 5≤x := floor5 (t:=0) h
    have f (i : Nat) := ih (x:=Mirror.step x) h i
    rw [Mirror.odds,Nat.pow_succ']
    rcases Nat.mod_two_eq_zero_or_one x with e|e
    · have eq : x=2*Mirror.step x := by unfold Mirror.step; rw [e]; simp; omega
      rw [e,Nat.zero_add]
      obtain ⟨u,v⟩ := f n
      constructor
      · intro w; specialize u w
        conv => lhs; rhs; rw [eq]
        rw [Nat.mul_left_comm, Nat.mul_assoc 2]; omega
      intro w; specialize v w
      conv => lhs; rhs; rhs; rw [eq]
      rw [Nat.mul_left_comm 14,Nat.mul_left_comm (8^n),Nat.mul_assoc 2]; omega
    have step : 20*x ≤ 14*Mirror.step x := by unfold Mirror.step; rw [e]; simp; omega
    rw [e]
    constructor
    · intro w
      cases n with
      | zero => omega
      | succ n =>
        have u := (f n).2 (by omega)
        have g := Nat.mul_le_mul_left (8^n) step
        rw [Nat.mul_left_comm] at g
        rw [Nat.pow_succ',Nat.mul_assoc 8]
        omega
    intro w
    have u := (f n).1 (by omega)
    have g := Nat.mul_le_mul_left (8^n) step
    rw [Nat.mul_left_comm,Nat.mul_left_comm _ 14] at g
    rw [Nat.mul_left_comm]; omega

theorem shift5_partner {x k n z s : Nat} (hx : x+5=2^(3*n)*k)
    (meet : run z s=run x (3*n)) (od : odds z s=2*n) :
    ∃ r v, s=3*n+r ∧ z=2^r*x+v ∧ v+5≤2^r*5 ∧
      ∃ u, u+v=2^r*5 ∧ Mirror.run u (3*n+r)=5 ∧ Mirror.odds u (3*n+r)=2*n := by
  obtain ⟨lap,wt⟩ := laps5 n
  have h := shadow hx
  rw [← meet] at h
  obtain ⟨u,e,c,g⟩ := partner (d:=0) h (by omega)
  have f := floor5 e
  rw [lap] at e
  have p := (pairs5 e n).1 (c.trans od)
  have l : 3*n ≤ s := by
    rcases Nat.le_total s (3*n) with l|l
    · have := (short l h (by omega)).2 (by omega); omega
    exact l
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.pow_zero,Nat.one_mul,Nat.add_comm (3*n),Nat.pow_add,Nat.mul_assoc,← hx,
    Nat.mul_add] at g
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_assoc ((2^3)^n)] at p
  have ub : u≤2^r*5 := Nat.le_of_mul_le_mul_left p (Nat.pow_pos (by decide : 0<8))
  exact ⟨r,2^r*5-u,rfl,by omega,by omega,u,by omega,e,c.trans od⟩

theorem shift5 {x k n z s : Nat} (hx : x+5=2^(3*n)*k)
    (meet : run z s=run x (3*n)) (od : odds z s=2*n) :
    ∃ r v, s=3*n+r ∧ z=2^r*x+v ∧ v+5≤2^r*5 := by
  obtain ⟨r,v,a,b,c,_⟩ := shift5_partner hx meet od
  exact ⟨r,v,a,b,c⟩

private theorem low {w : Nat} (j : Nat) (p : 0<w) (h : w≤2) : run w j ≤ 2 := by
  induction j generalizing w with
  | zero => exact h
  | succ j ih =>
    rw [run]
    apply ih <;> unfold step <;> split <;> omega

private theorem four {w : Nat} (j : Nat) (p : 0<w) (h : w≤4) : run w j ≤ 8 := by
  have g : w=1 ∨ w=2 ∨ w=3 ∨ w=4 ∨ w=5 ∨ w=8 := by omega
  clear h p
  induction j generalizing w with
  | zero => rw [run]; omega
  | succ j ih =>
    rw [run]
    apply ih
    rcases g with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem tiny {r w j : Nat} (p : 0<w)
    (l : 2^r*w<run w j) (u : run w j + 5≤2^r*5) : False := by
  have h : w≤4 := by
    apply Nat.le_of_not_gt; intro c
    have := Nat.mul_le_mul_left (2^r) (by omega : 5≤w)
    omega
  have d := four j p h
  by_cases a : w≤2
  · have := low j p a
    have := Nat.le_mul_of_pos_right (2^r) p
    have := Nat.one_le_two_pow (n:=r)
    omega
  have := Nat.mul_le_mul_left (2^r) (by omega : 3≤w)
  omega

theorem trace_count {x y : Nat} {w : List Bool} (h : trace 1 x w y) :
    odds x w.length=count w := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,odds,count,h.1]
    exact congrArg (b.toNat+·) (ih h.2)

/-- Pull the suffix back across the multiple of 3^d while preserving
its entire parity word. -/
theorem peel {x z j r v q : Nat} (meet : run z j=2^r*x+v)
    (d : 0<odds z j) (hq : x=3^odds z j*q) :
    ∃ w, 0<w ∧ run w j=v ∧ odds w j=odds z j ∧ 2^j*2^r*q+w=z ∧
      3^odds z j*w ≤ 2^j*v := by
  have pv : 0<v := by
    have e := terminal d
    have m : 3∣3^odds z j := by simpa using Nat.pow_dvd_pow 3 d
    by_cases h : v=0
    · rw [meet,h,Nat.add_zero] at e
      exact False.elim (e (Nat.mod_eq_zero_of_dvd
        (Nat.dvd_trans (Nat.dvd_trans m ⟨q,hq⟩) (Nat.dvd_mul_left ..))))
    omega
  obtain ⟨u,tr,len,wt⟩ := NearBudget.actual z j
  have a := affine_trace (b:=1) rfl u tr
  rw [len,wt,meet,hq,Nat.one_mul,Nat.mul_add,
    Nat.mul_left_comm (2^r) (3^_),Nat.mul_left_comm (2^j) (3^_),
    ← Nat.mul_assoc (2^j) (2^r)] at a
  obtain ⟨w,p,g⟩ := lift pv u (by
    rw [len,wt]
    have h := congrArg (· % (3^odds z j)) a
    rw [Nat.add_mod,Nat.add_mod (3^_ * _) (Family.correction u),
      Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right ..),
      Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right (3^odds z j) z),
      Nat.zero_add,Nat.zero_add,Nat.mod_mod,Nat.mod_mod] at h
    exact h)
  have f := affine_trace (b:=1) rfl u g
  rw [len,wt,Nat.one_mul] at f
  rw [f,← Nat.add_assoc,← Nat.mul_add] at a
  have e := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3))
    (Nat.add_right_cancel a)
  have ret := returns _ g
  rw [len,NearBudget.one] at ret
  have cnt := trace_count g
  rw [len,wt] at cnt
  exact ⟨w,p,ret,cnt,e,by omega⟩

/-- The extra odd steps can be stripped from a hypothetical shortcut
when their power of three divides the original start. -/
theorem strip_extra {x z j r v : Nat} (meet : run z j=2^r*x+v)
    (small : v+5≤2^r*5) (d : 0<odds z j) (dv : 3^odds z j ∣ x) : x≤z := by
  obtain ⟨q,hq⟩ := dv
  obtain ⟨w,p,ret,_,e,f⟩ := peel meet d hq
  by_cases b : 3^odds z j ≤ 2^j*2^r
  · rw [hq]
    exact Nat.le_trans (Nat.mul_le_mul_right q b) (by omega)
  have l := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge b) p
  apply False.elim
  apply tiny (j:=j) (r:=r) p _ (by rwa [ret])
  apply Nat.lt_of_mul_lt_mul_left (a:=2^j)
  rw [ret,← Nat.mul_assoc]
  omega

theorem protected_start {x k n z s : Nat} (hx : x+5=2^(3*n)*k) (big : 22≤k)
    (meet : run z s=run x (3*n)) (dv : 3^(odds z s - 2*n) ∣ x) :
    x≤z := by
  by_cases l : s≤3*n
  · have h := shadow hx
    rw [← meet] at h
    have := deadline l h
    omega
  by_cases d : odds z s≤2*n
  · have h := shadow hx
    rw [← meet] at h
    have := longer (Nat.lt_of_not_ge l) big h (by rw [(laps5 n).2]; exact d)
    omega
  obtain ⟨j,u,a⟩ := suffix (Nat.le_of_not_ge d)
  have g : run (run z j) (s-j)=run x (3*n) := by
    rw [← run_add,Nat.add_sub_of_le u,meet]
  obtain ⟨r,v,_,p,h⟩ := shift5 hx g a
  have e := odds_add z j (s-j)
  rw [Nat.add_sub_of_le u,a] at e
  apply strip_extra p h (by omega)
  rwa [show odds z j=odds z s-2*n by omega]

open Progressions

theorem construct (T D : Nat) :
    ∃ k x, 22*3^D≤k ∧ k<23*3^D ∧ x+5=2^T*k ∧ 3^D ∣ x := by
  let m := 3^D
  have pm : 0<m := Nat.pow_pos (by decide)
  obtain ⟨i,p,e⟩ := period m (2^T) pm ((unit2 (odd_pow D)).pow_right _)
  let a := (2^T)^(i-1)*5
  let k := 22*m+a%m
  have ck : EqMod m k a := by
    unfold EqMod k
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left ..),
      Nat.zero_add,Nat.mod_mod,Nat.mod_mod]
  have z : EqMod m (2^T*k) 5 := by
    apply ((EqMod.refl _).mul ck).trans
    unfold a
    rw [← Nat.mul_assoc,← Nat.pow_succ',show (i-1).succ=i by omega]
    simpa using e.mul (EqMod.refl 5)
  have l : 22≤k := by unfold k; omega
  have u : 5≤2^T*k := Nat.le_trans (by omega : 5≤k) (Nat.le_mul_of_pos_left _
    (Nat.pow_pos (by decide)))
  have := Nat.mod_lt a pm
  exact ⟨k,2^T*k-5,by change 22*m≤k; unfold k; omega,by change k<23*m; unfold k; omega,by omega,(EqMod.diff u).mp z⟩

theorem complement_odds {z y i k : Nat} (eq : z+y=2^i*k) (p : 0<y) :
    odds z i=Mirror.odds y i := by
  suffices ∀ z y i k, z+y=2^i*k → 0<y → odds z i=Mirror.odds y i from this z y i k eq p
  clear eq p z y i k
  intro z y i
  induction i generalizing z y with
  | zero => intros; rfl
  | succ i ih =>
    intro k e p
    have f : 2*Mirror.step y + y%2=3^(y%2)*y := by
      unfold Mirror.step
      split
      · rename_i h; rw [h]; omega
      rw [show y%2=1 by omega]; omega
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    rw [odds,Mirror.odds,show z%2=y%2 by omega]
    apply congrArg (y%2+·)
    apply ih _ _ (3^(y%2)*k)
    · rw [Nat.mul_left_comm (2^i)]
      unfold step
      split
      · rw [show y%2=0 by omega] at f ⊢; omega
      rw [show y%2=1 by omega] at f ⊢; omega
    unfold Mirror.step; split <;> omega

theorem shadow_odds {x t k : Nat} (hx : x+5=2^t*k) :
    odds x t=Mirror.odds 5 t := by
  exact complement_odds hx (by decide)

/-- At every endpoint in the first 3n steps, a smaller positive
ancestor requires more than D *additional* odd steps. The competitors
need not share a time, parity word, or odd count. -/
theorem arbitrary_budget (n D : Nat) :
    ∃ x, 2^(3*n)*(22*3^D) ≤ x+5 ∧ x+5 < 2^(3*n)*(23*3^D) ∧
      3^D ∣ x ∧ 2^(3*n) ∣ x+5 ∧
      ∀ t≤3*n, ∀ z<x, ∀ s, run z s=run x t → odds x t+D < odds z s := by
  obtain ⟨k,x,l,u,hx,dv⟩ := construct (3*n) D
  have g := l
  have l : 22≤k := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))) g
  refine ⟨x,by rw [hx]; exact Nat.mul_le_mul_left _ g,
    by rw [hx]; exact Nat.mul_lt_mul_of_pos_left u (Nat.pow_pos (by decide)),
    dv,⟨k,hx⟩,fun t h z p s meet => ?_⟩
  let i := 3*n-t
  have e : t+i=3*n := Nat.add_sub_of_le h
  have r : run z (s+i)=run x (3*n) := by
    rw [run_add,meet,← run_add,e]
  have f := odds_add x t i
  rw [e,shadow_odds hx,(laps5 n).2] at f
  apply Nat.lt_of_not_ge
  intro small
  have g : odds z (s+i)-2*n ≤ D := by rw [odds_add,meet]; omega
  exact Nat.not_le_of_lt p (protected_start hx l r (Nat.dvd_trans (Nat.pow_dvd_pow _ g) dv))

end Collatz.Maximal
