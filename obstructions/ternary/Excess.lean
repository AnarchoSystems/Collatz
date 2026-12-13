import obstructions.ternary.Partners
namespace Collatz.Maximal

theorem rise_cap (z t : Nat) :
    2^odds z t * (run z t+1) ≤ 3^odds z t * (z+1) := by
  induction t generalizing z with
  | zero => simp [run,odds]
  | succ t ih =>
    have e : 2^(z%2)*(step z+1) ≤ 3^(z%2)*(z+1) := by
      unfold step; split
      · rename_i h; rw [h]; omega
      rw [show z%2=1 by omega]; omega
    rw [odds,run,Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_comm (3^(z%2)),
      Nat.mul_assoc (3^_)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (ih _))
      (by rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ e)

/-- A competitor with h odd steps in excess of the ternary protection
produces a small seed whose D-odd segment stays near or above critical
slope. Both bounds are independent of the observation length. -/
theorem partner_seed {x z j r v q D h : Nat} (meet : run z j=2^r*x+v)
    (small : v+5≤2^r*5) (d : 0<D) (hq : x=3^D*q)
    (p : z<x) (a : odds z j=D+h) :
    ∃ w i, 0<w ∧ 2^h*w < 5*3^h ∧ odds w i=D ∧ run w i=v ∧ 2^i*2^h*2^r < 3^D*3^h := by
  obtain ⟨l,u,b⟩ := suffix (z:=z) (s:=j) (a:=D) (by omega)
  let i := j-l
  have c := odds_add z l (j-l)
  rw [Nat.add_sub_of_le u,b] at c
  have e : run (run z l) i=2^r*x+v := by
    unfold i; rw [← run_add,Nat.add_sub_of_le u,meet]
  have od : odds (run z l) i=D := b
  obtain ⟨w,pw,ret,cnt,f,g⟩ := peel (q:=q) e (by omega) (by rw [od,hq])
  rw [od] at cnt g
  have cap := rise_cap z l
  rw [show odds z l=h by omega] at cap
  have ub := Nat.le_trans cap (Nat.mul_le_mul_left _ (show z+1≤x from p))
  have cost : 2^i*2^h*2^r < 3^D*3^h := by
    apply Nat.lt_of_mul_lt_mul_right (a:=q)
    have m := Nat.mul_lt_mul_of_pos_left (show 2^i*2^r*q<run z l+1 by omega)
      (Nat.pow_pos (by decide : 0<2) : 0<2^h)
    rw [hq] at ub
    rw [show 2^i*2^h*2^r*q=2^h*(2^i*2^r*q) by ac_rfl,
        show 3^D*3^h*q=3^h*(3^D*q) by ac_rfl]
    exact Nat.lt_of_lt_of_le m ub
  refine ⟨w,i,pw,?_,cnt,ret,cost⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=3^D)
  have f1 := Nat.mul_le_mul_left (2^h) (Nat.le_trans g
    (Nat.mul_le_mul_left _ (by omega : v≤2^r*5)))
  rw [Nat.mul_left_comm,show 2^h*(2^i*(2^r*5))=5*(2^i*2^h*2^r) by ac_rfl] at f1
  rw [Nat.mul_left_comm _ 5]
  exact Nat.lt_of_le_of_lt f1 (Nat.mul_lt_mul_of_pos_left cost (by decide))

theorem small_seed {x z j r v q D h : Nat} (meet : run z j=2^r*x+v)
    (small : v+5≤2^r*5) (d : 0<D) (hq : x=3^D*q)
    (p : z<x) (a : odds z j=D+h) :
    ∃ w i, 0<w ∧ 2^h*w < 5*3^h ∧ odds w i=D ∧ 2^i*2^h < 3^D*3^h := by
  obtain ⟨w,i,pw,sz,cnt,_,cost⟩ := partner_seed meet small d hq p a
  exact ⟨w,i,pw,sz,cnt,Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _
    (Nat.pow_pos (by decide))) cost⟩

theorem partner_from_meeting {x z k n s D H : Nat} (hx : x+5=2^(3*n)*k)
    (big : 22≤k) (d : 0<D) (dv : 3^D ∣ x) (p : z<x)
    (meet : run z s=run x (3*n)) (od : odds z s≤2*n+D+H) :
    ∃ w i r u m h, 0<w ∧ h≤H ∧ 2^h*w<5*3^h ∧ odds w i=D ∧
      2^i*2^h*2^r<3^D*3^h ∧ u+run w i=2^r*5 ∧
      Mirror.run u (3*m+r)=5 ∧ Mirror.odds u (3*m+r)=2*m ∧
      50^m*u≤49^m*(2^r*5) := by
  have large : 2*n+D<odds z s := by
    apply Nat.lt_of_not_ge
    intro no
    exact Nat.not_le_of_lt p (protected_start hx big meet
      (Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega : odds z s-2*n≤D)) dv))
  obtain ⟨j,u,a⟩ := suffix (z:=z) (s:=s) (a:=2*n) (by omega)
  have f : run (run z j) (s-j)=run x (3*n) := by
    rw [← run_add,Nat.add_sub_of_le u,meet]
  obtain ⟨r,v,_,m,c,y,eq,hit,wt⟩ := shift5_partner hx f a
  have e := odds_add z j (s-j)
  rw [Nat.add_sub_of_le u,a] at e
  obtain ⟨q,hq⟩ := dv
  obtain ⟨h,hh⟩ := Nat.exists_eq_add_of_le (by omega : D≤odds z j)
  obtain ⟨w,i,pw,sz,cnt,ret,g⟩ := partner_seed m c d hq p hh
  obtain ⟨b,_,fin,o,_,bound⟩ := trim5 hit wt
  exact ⟨w,i,r,y,b,h,pw,by omega,sz,cnt,g,by rw [ret,eq],fin,o,bound⟩

theorem seed_from_meeting {x z k n s D H : Nat} (hx : x+5=2^(3*n)*k)
    (big : 22≤k) (d : 0<D) (dv : 3^D ∣ x) (p : z<x)
    (meet : run z s=run x (3*n)) (od : odds z s≤2*n+D+H) :
    ∃ w i, 0<w ∧ 2^H*w < 5*3^H ∧ odds w i=D ∧ 2^i < 3^(D+H) := by
  obtain ⟨w,i,r,_,_,h,pw,hl,sz,cnt,cost,_⟩ := partner_from_meeting hx big d dv p meet od
  have g := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos r)) cost
  refine ⟨w,i,pw,?_,cnt,?_⟩
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.pow_add,Nat.pow_add,Nat.mul_right_comm,← Nat.mul_assoc 5]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right sz (Nat.pow_pos (by decide)))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) _))
  rw [Nat.pow_add]
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _
    (Nat.pow_pos (by decide))) g) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hl))

theorem late_seed {w i D H : Nat} (cnt : odds w i=D) (cost : 2^i < 3^(D+H))
    (p : Nat) (r : run w p=1) : D < 5*(p+H+1) := by
  apply Nat.lt_of_not_ge
  intro no
  have l := odds_le w i
  have pi : p≤i := by omega
  let m := (i-p)/2
  have t : 2*m ≤ i-p ∧ i-p ≤ 2*m+1 := by unfold m; omega
  have c := odds_add w p (i-p)
  rw [Nat.add_sub_of_le pi,r,cnt] at c
  have e := odds_add 1 (2*m) (i-p-2*m)
  rw [Nat.add_sub_of_le t.1,tail_ones] at e
  have := odds_le (run 1 (2*m)) (i-p-2*m)
  have := odds_le w p
  have b : 4*(p+H+1)≤m := by omega
  let a := p+H+1
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le b
  have d : 3^(D+H) ≤ 4^m := by
    apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3) (by unfold a; omega : D+H≤5*a+j))
    rw [show m=4*a+j from hj,Nat.pow_add,Nat.pow_add,Nat.pow_mul,Nat.pow_mul 4]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 3^5≤4^4) _)
      (Nat.pow_le_pow_left (by decide : 3≤4) _)
  have y := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2*m≤i)
  rw [Nat.pow_mul] at y
  exact Nat.not_le_of_lt cost (Nat.le_trans d y)

/-- Each odd input at most B increases the normalized trajectory
by at least 1/(3B) of its initial value. -/
theorem gain (w i B : Nat) (bounded : ∀ j, run w j ≤ B) :
    3^odds w i * ((3*B+odds w i)*w) ≤ 2^i*(3*B*run w i) := by
  induction i generalizing w with
  | zero => simp [run,odds]
  | succ i ih =>
    have p : w≤B := bounded 0
    have e : 3^(w%2)*((3*B+(w%2+odds (step w) i))*w) ≤
        2*((3*B+odds (step w) i)*step w) := by
      let k := odds (step w) i
      by_cases h : w%2=0
      · have : 2*step w=w := by unfold step; rw [h]; simp; omega
        rw [h,Nat.pow_zero,Nat.one_mul,Nat.zero_add,Nat.mul_left_comm 2,this]
        exact Nat.le_refl _
      have h' : w%2=1 := by omega
      have u : 2*step w=3*w+1 := by unfold step; rw [h']; simp; omega
      rw [h',Nat.pow_one,Nat.mul_left_comm 2,u,
          show 3*B+(1+odds (step w) i)=3*B+odds (step w) i+1 by omega,
          Nat.succ_mul (3*B+odds (step w) i),Nat.mul_add,Nat.mul_add (3*B+odds (step w) i),
          Nat.mul_left_comm 3]
      omega
    rw [odds,run,Nat.pow_add,Nat.mul_comm (3^(w%2)),Nat.mul_assoc,
      Nat.pow_succ',Nat.mul_assoc 2]
    apply Nat.le_trans (Nat.mul_le_mul_left _ e)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left 2 (ih _ (fun j => bounded (j+1)))

theorem bounded_seed {w i D H B : Nat} (pw : 0<w) (cnt : odds w i=D)
    (cost : 2^i<3^(D+H)) (bound : ∀ j, run w j ≤ B) :
    D < 3^H*(3*B*B) := by
  have b := gain w i B bound
  rw [cnt] at b
  have pb : 0<B := Nat.lt_of_lt_of_le pw (bound 0)
  have f := Nat.mul_le_mul_left (3*B) (bound i)
  have m := Nat.mul_lt_mul_of_pos_right cost (Nat.mul_pos (Nat.mul_pos (by decide : 0<3) pb) pb)
  rw [Nat.pow_add,Nat.mul_assoc (3^D)] at m
  have e := Nat.lt_of_mul_lt_mul_left
    (Nat.lt_of_le_of_lt (Nat.le_trans b (Nat.mul_le_mul_left _ f)) m)
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left ..) (Nat.le_mul_of_pos_right _ pw)) e

/-- This hypothesis only asks for success somewhere at each scale.
The starting point, horizon, competitor and meeting time may all vary. -/
def Frequent (H : Nat) :=
  ∀ N : Nat, ∃ D x k n z s : Nat, N<D ∧ 3^D ∣ x ∧ x+5=2^(3*n)*k ∧
    22≤k ∧ z<x ∧ run z s=run x (3*n) ∧ odds z s≤2*n+D+H

theorem escape_from_shortcuts {H : Nat} (freq : Frequent H) :
    ∃ w, 0<w ∧ 2^H*w<5*3^H ∧ Escapes w := by
  apply Classical.byContradiction
  intro no
  have uniform (W : Nat) : ∃ B, ∀ w≤W, 0<w → 2^H*w<5*3^H → ∀ i, run w i ≤ B := by
    induction W with
    | zero => exact ⟨0,fun _ l h => by omega⟩
    | succ W ih =>
      obtain ⟨B,u⟩ := ih
      by_cases c : 2^H*(W+1)<5*3^H
      · have h : ∃ i j, i<j ∧ run (W+1) i=run (W+1) j := by
          apply Classical.byContradiction
          intro h
          exact no ⟨W+1,Nat.succ_pos _,c,fun i j l e => h ⟨i,j,l,e⟩⟩
        obtain ⟨i,j,l,e⟩ := h
        obtain ⟨A,b⟩ := repeat_bound _ _ _ l e
        refine ⟨A+B,fun w l pw g i => ?_⟩
        by_cases f : w=W+1
        · rw [f]; exact Nat.le_trans (b _) (Nat.le_add_right ..)
        exact Nat.le_trans (u w (by omega) pw g i) (Nat.le_add_left ..)
      exact ⟨B,fun w l pw g => u w (by
        have : w≠W+1 := by intro e; subst w; contradiction
        omega) pw g⟩
  obtain ⟨B,b⟩ := uniform (5*3^H)
  obtain ⟨D,x,k,n,z,s,l,dv,hx,big,p,m,o⟩ := freq (3^H*(3*B*B))
  obtain ⟨w,i,pw,sz,cnt,g⟩ := seed_from_meeting hx big (by omega) dv p m o
  have le := Nat.le_trans (Nat.le_mul_of_pos_left w (Nat.two_pow_pos H)) (Nat.le_of_lt sz)
  have := bounded_seed pw cnt g (b w le pw sz)
  omega

theorem shortcut_refutes {H : Nat} (freq : Frequent H) : ¬ Conjecture := by
  intro c
  obtain ⟨w,pw,_,esc⟩ := escape_from_shortcuts freq
  obtain ⟨p,hp⟩ := hits w (c w pw)
  have := esc.high p
  omega

def halves (B T : Nat) : Bool :=
  (List.range B).all fun n => decide (n ≤ 1) || dropsW (n/2+1) n T

set_option maxHeartbeats 0 in
theorem halves16 : halves (2^16) 154 = true := by decide +kernel

theorem halving_time {B T : Nat} (ok : halves B T = true)
    (k w : Nat) (pw : 0<w) (b : w<B) (l : w<2^k) :
    ∃ p, p≤k*T ∧ run w p=1 := by
  induction k generalizing w with
  | zero => simp at l; omega
  | succ k ih =>
    simp only [halves,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok w b with h|h
    · exact ⟨0,Nat.zero_le _,show w=1 by omega⟩
    have drop (x t : Nat) (a : dropsW (w/2+1) x t = true) :
        ∃ j, j≤t ∧ run x j≤w/2 := by
      induction t generalizing x with
      | zero =>
        simp only [dropsW,decide_eq_true_eq] at a
        exact ⟨0,by decide,show x≤w/2 by omega⟩
      | succ t recu =>
        simp only [dropsW,Bool.or_eq_true,decide_eq_true_eq] at a
        rcases a with a|a
        · exact ⟨0,Nat.zero_le _,show x≤w/2 by omega⟩
        obtain ⟨j,u,g⟩ := recu _ a
        exact ⟨j+1,by omega,g⟩
    obtain ⟨j,u,g⟩ := drop _ _ h
    rw [Nat.pow_succ] at l
    obtain ⟨p,r,e⟩ := ih _ (run_pos w j pw) (by omega) (by omega)
    exact ⟨j+p,by rw [Nat.succ_mul]; omega,by rw [run_add,e]⟩

/-- Uniform in the length of the initial mirror shadow. -/
theorem extra23 {x k n D : Nat} (hx : x+5=2^(3*n)*k)
    (big : 22≤k) (d : 12440≤D) (dv : 3^D ∣ x) :
    ∀ t≤3*n, ∀ z<x, ∀ s, run z s=run x t → odds x t+D+23 < odds z s := by
  intro t h z p s meet
  let i := 3*n-t
  have e : t+i=3*n := Nat.add_sub_of_le h
  have r : run z (s+i)=run x (3*n) := by
    rw [run_add,meet,← run_add,e]
  have f := odds_add x t i
  rw [e,shadow_odds hx,(laps5 n).2] at f
  apply Nat.lt_of_not_ge
  intro small
  have g : odds z (s+i)≤2*n+D+23 := by rw [odds_add,meet]; omega
  obtain ⟨w,j,pw,sz,cnt,cost⟩ := seed_from_meeting hx big (by omega) dv p r g
  have b : w<2^16 := by omega
  obtain ⟨a,u,v⟩ := halving_time halves16 16 w pw b b
  have := late_seed cnt cost a v
  omega

end Collatz.Maximal
