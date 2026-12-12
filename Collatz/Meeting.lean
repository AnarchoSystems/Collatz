import Collatz.Coupling

namespace Collatz.Coupling
open Return Horizon Boundaries

def Hit (x y a b k : Nat) :=
  run x k = run y k ∧ a+odds x k=b+odds y k

theorem Hit.more {x y a b k : Nat} (e : Hit x y a b k) (t : Nat) : Hit x y a b (k+t) := by
  unfold Hit
  rw [run_add,run_add,odds_add,odds_add,← Nat.add_assoc,← Nat.add_assoc,e.1,e.2]
  exact ⟨rfl,rfl⟩

theorem parallel (D x y a : Nat) (l : x≤y) (u : y≤x+D) :
    ∃ j, Hit (x+3^a*j) (y+3^a*j) a a (2*D+3) := by
  by_cases eq : x=y
  · subst y; exact ⟨0,rfl,rfl⟩
  by_cases adj : x+1=y
  · subst y
    obtain ⟨i,e⟩ := Translate.pick x a 4 (by decide)
    have h : Hit (x+3^a*i) (x+1+3^a*i) a a 3 := by
      rw [Nat.add_right_comm x 1]
      have w : x+3^a*i = 4+2^3*((x+3^a*i)/8) := by omega
      generalize x+3^a*i = z at *
      unfold Hit
      rw [w,Nat.add_right_comm 4,affine,affine,shift_odds,shift_odds]
      exact ⟨rfl,rfl⟩
    rw [Nat.add_comm (2*D)]
    exact ⟨i,h.more _⟩
  have good : ∃ i, let m := x+3^a*i; let n := y+3^a*i
                    (m%2 = 0 ∧ n%2 = 0) ∨ (m%4 = 1 ∧ n%4 = 2) ∨ (m%4 = 2 ∧ n%4 = 1) := by
    obtain ⟨i,e⟩ := Translate.pick x a 0 (by decide)
    obtain ⟨j,f⟩ := Translate.pick x a 1 (by decide)
    obtain ⟨k,g⟩ := Translate.pick x a 2 (by decide)
    by_cases h : (y-x)%2 = 0
    · exact ⟨i,by dsimp; omega⟩
    by_cases r : (y-x)%4 = 1
    · exact ⟨j,by dsimp; omega⟩
    exact ⟨k,by dsimp; omega⟩
  obtain ⟨i,g⟩ := good
  obtain ⟨t,short,h,v,d⟩ := Translate.small _ _ (by omega : x+3^a*i+1 < y+3^a*i) g
  obtain ⟨j,b⟩ := parallel (D-1) _ _ (a+odds (x+3^a*i) t) v (by omega)
  refine ⟨i+2^t*j,?_⟩
  have w (z : Nat) : z+3^a*(i+2^t*j) = z+3^a*i+2^t*(3^a*j) := by
    rw [Nat.mul_add,Nat.mul_left_comm (3^a) (2^t),Nat.add_assoc]
  have z (c : Nat) : 3^c*(3^a*j) = 3^(a+c)*j := by
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm c]
  rw [show 2*D+3=t+(2*(D-1)+3)+(2-t) by omega]
  apply Hit.more
  unfold Hit
  simp only [w,run_add _ t,odds_add _ t,affine,shift_odds,z,← Nat.add_assoc a,← h]
  exact b
termination_by D
decreasing_by omega

def miss (x y a b k : Nat) : Nat :=
  total (fun j => if run (x+3^a*j) k = run (y+3^b*j) k ∧
    a+odds (x+3^a*j) k=b+odds (y+3^b*j) k then 0 else 1) 0 (2^k)

theorem bounded (x y a b k : Nat) : miss x y a b k ≤ 2^k := by
  unfold miss
  exact Nat.le_trans (sum_mono (g:=fun _ => 1) _ _ (by intro i; split <;> omega))
    (by rw [sum_constant,Nat.mul_one]; omega)

theorem symm (x y a b k : Nat) : miss x y a b k = miss y x b a k := by
  unfold miss
  congr 1
  funext i
  split <;> split <;> simp_all [eq_comm]

theorem divide (x y a b k : Nat) :
    miss x y a b (k+1) =
    miss (step x) (step y) (a+x%2) (b+y%2) k +
    miss (step (x+3^a)) (step (y+3^b)) (a+(x+3^a)%2) (b+(y+3^b)%2) k := by
  have e (u v j : Nat) : Hit (u+3^a*(2*j)) (v+3^b*(2*j)) a b (k+1) ↔
      Hit (step u+3^(a+u%2)*j) (step v+3^(b+v%2)*j) (a+u%2) (b+v%2) k := by
    unfold Hit
    rw [run,run,odds,odds,half,half,Nat.mul_left_comm (3^a),Nat.mul_left_comm (3^b),
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,← Nat.add_assoc,← Nat.add_assoc]
  unfold miss
  rw [Nat.pow_succ',split_sum]
  congr 2
  · funext j
    have h := e x y j; unfold Hit at h; split <;> split <;> simp_all
  · funext j
    simp only [Nat.mul_succ,← Nat.add_assoc,Nat.add_right_comm x _ (3^a),Nat.add_right_comm y _ (3^b)]
    have h := e (x+3^a) (y+3^b) j; unfold Hit at h; split <;> split <;> simp_all

theorem reached (x a k : Nat) : miss x x a a k = 0 := by
  simp [miss,sum_constant]

def Near (x y a b d w : Nat) :=
  (a≤b ∧ b≤a+d ∧ Fits x y (b-a) w) ∨ (b≤a ∧ a≤b+d ∧ Fits y x (a-b) w)

theorem flip_fit {x y w : Nat} (h : Fits x y 0 w) : Fits y x 0 w :=
  by simpa [Fits,and_comm] using h

theorem Near.flip {x y a b d w : Nat} (h : Near x y a b d w) :
    Near y x b a d w := Or.symm h

theorem advance (x y a b d w : Nat) (l : a≤b) (bnd : b≤a+d)
    (h : Fits x y (b-a) w) :
    Near (step x) (step y) (a+x%2) (b+y%2) (d+1) (2*w+2) := by
  have grow (u v e p : Nat) (f : Fits u v e (charge p w)) : Fits u v e (2*w+2) := by
    have := Nat.mul_le_mul_left (3^e) (Nat.pow_le_pow_left
      (show charge p w ≤ 2*w+2 by unfold charge; split <;> omega) 2)
    unfold Fits at *
    omega
  by_cases q : a+x%2 ≤ b+y%2
  · exact Or.inl ⟨q,by omega,grow _ _ _ _ (step_fit h (by omega))⟩
  rw [show b-a=0 by omega] at h
  exact Or.inr ⟨by omega,by omega,grow _ _ _ _ (step_fit (flip_fit h) (by omega))⟩

theorem Near.next {x y a b d w : Nat} (h : Near x y a b d w) (i : Nat) :
    Near (step (x+3^a*i)) (step (y+3^b*i)) (a+(x+3^a*i)%2) (b+(y+3^b*i)%2)
      (d+1) (2*w+2) := by
  rcases h with ⟨l,u,g⟩|⟨l,u,g⟩
  · exact advance _ _ _ _ _ _ l u (shift_fit l g i)
  exact (advance _ _ _ _ _ _ l u (shift_fit l g i)).flip

def chance (x y a b D : Nat) := ∃ i, Hit (x+3^a*i) (y+3^b*i) a b D

theorem branch {x y a b D : Nat} (h : chance x y a b (D+1)) :
    chance (step x) (step y) (a+x%2) (b+y%2) D ∨
    chance (step (x+3^a)) (step (y+3^b)) (a+(x+3^a)%2) (b+(y+3^b)%2) D := by
  have e (u v j : Nat) (p : Hit (u+3^a*(2*j)) (v+3^b*(2*j)) a b (D+1)) :
      chance (step u) (step v) (a+u%2) (b+v%2) D := by
    unfold Hit at p
    rw [run,run,odds,odds,half,half,Nat.mul_left_comm (3^a),Nat.mul_left_comm (3^b),
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,← Nat.add_assoc,← Nat.add_assoc] at p
    exact ⟨j,p⟩
  obtain ⟨i,p⟩ := h
  rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with g|g
  · rw [g] at p; exact Or.inl (e _ _ _ p)
  rw [g,Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc y,
    Nat.add_right_comm x,Nat.add_right_comm y] at p
  exact Or.inr (e _ _ _ p)

theorem batch (D k A L x y a b d w : Nat) (h : Near x y a b d w)
    (bound : ∀ u v i j r z, Near u v i j r z → r ≤ d+D → z+2 ≤ 2^D*(w+2) →
      A*miss u v i j k ≤ L) :
    A*miss x y a b (k+D) ≤ 2^D*L ∧
    (chance x y a b D → A*miss x y a b (k+D)+L ≤ 2^D*L) := by
  induction D generalizing x y a b d w with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul,Nat.add_zero] at *
    refine ⟨bound _ _ _ _ _ _ h (by omega) (by omega),?_⟩
    rintro ⟨i,u,v⟩
    simp only [odds,run,Nat.add_zero] at u v
    subst b
    have := Nat.add_right_cancel u
    subst y
    simp [reached]
  | succ D ih =>
    have g (u v i j : Nat) (p : Near u v i j (d+1) (2*w+2)) :=
      ih u v i j _ _ p (fun m n c e r z hz hr hw =>
        bound m n c e r z hz (by omega) (by
          rw [Nat.pow_succ,Nat.mul_assoc,show 2*(w+2)=2*w+2+2 by omega]; exact hw))
    have v := h.next 0
    simp only [Nat.mul_zero,Nat.add_zero] at v
    have u := h.next 1
    simp only [Nat.mul_one] at u
    obtain ⟨i,ii⟩ := g _ _ _ _ v
    obtain ⟨j,jj⟩ := g _ _ _ _ u
    rw [← Nat.add_assoc,divide,Nat.mul_add,Nat.pow_succ',Nat.mul_assoc]
    refine ⟨by omega,fun c => ?_⟩
    rcases branch c with p|p
    · have := ii p; omega
    · have := jj p; omega

theorem small_chance (x y a w R : Nat) (l : w ≤ R) (h : Fits x y 0 w) :
    chance x y a a (2*R^2+3) := by
  simp only [Fits,Nat.pow_zero,Nat.one_mul] at h
  have := Nat.pow_le_pow_left l 2
  rcases Nat.le_total x y with q|q
  · exact parallel _ x y a q (by omega)
  obtain ⟨i,u,v⟩ := parallel (R^2) y x a q (by omega)
  exact ⟨i,u.symm,v.symm⟩

def Q (H : Nat) := scale H * base H
def Bill (H C k x y a b w : Nat) :=
  k*base H*miss x y a b k ≤ 2^k*(price H (b-a) x y w+C*Q H)
def All (H C k : Nat) :=
  ∀ x y a b w, a≤b → Fits x y (b-a) w → Bill H C k x y a b w

theorem initial {H C k : Nat} (p : 0<H) (l : k≤C) : All H C k := by
  intro x y a b w _ _
  unfold Bill
  rw [Nat.mul_comm _ (miss ..)]
  have u : base H ≤ Q H := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) p)
  exact Nat.mul_le_mul (bounded ..) (Nat.le_trans (Nat.mul_le_mul l u) (Nat.le_add_left ..))

def expense (R D : Nat) := 1000000000+2^D*(R+2)+22*D

theorem restart {H C k R D x y a w : Nat} (p : 0<H) (dh : D ≤ H)
    (budget : 2^D*(expense R D+D) ≤ C)
    (prev : All H C k) (win : chance x y a a D)
    (h : Fits x y 0 w) (l : w ≤ R) :
    Bill H C (k+D) x y a a w := by
  let E := expense R D
  let L := 2^k*((E+C)*Q H)
  have f (u v i j z : Nat) (o : i≤j) (g : Fits u v (j-i) z)
      (b : j-i ≤ D) (s : z+2 ≤ 2^D*(w+2)) :
      k*base H*miss u v i j k ≤ L := by
    have q := upper H (j-i) u v z p (by omega)
    have r := Nat.mul_le_mul_left (2^D) (Nat.add_le_add_right l 2)
    have m : 1000000000+z+22*(j-i) ≤ E := by unfold E expense; omega
    apply Nat.le_trans (prev _ _ _ _ _ o g)
    unfold L
    rw [Nat.add_mul]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.le_trans q (Nat.mul_le_mul_right _ m)) _)
  have v : Near x y a a 0 w := Or.inl ⟨by omega,by omega,by simpa using h⟩
  have t := (batch D k (k*base H) L _ _ _ _ _ _ v (by
    intro u v i j r z g hr hz
    rcases g with ⟨m,n,q⟩|⟨m,n,q⟩
    · exact f _ _ _ _ _ m q (by omega) hz
    rw [symm]
    exact f _ _ _ _ _ m q (by omega) hz)).2 win
  have u : base H ≤ Q H := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) p)
  have add' : D*base H*miss x y a a (k+D) ≤ 2^D*(2^k*(D*Q H)) := by
    rw [← Nat.mul_assoc (2^D),← Nat.pow_add,Nat.add_comm D k,Nat.mul_comm _ (miss ..)]
    exact Nat.mul_le_mul (bounded ..) (Nat.mul_le_mul_left _ u)
  have cover : 2^D*(2^k*((E+D)*Q H)) ≤ L := by
    rw [Nat.mul_left_comm,← Nat.mul_assoc (2^D)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_trans budget (Nat.le_add_left ..)))
  unfold Bill
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_add]
  unfold L at t cover
  rw [Nat.add_mul E C,Nat.mul_add,Nat.mul_add (2^D)] at t
  rw [Nat.add_mul E D,Nat.mul_add,Nat.mul_add (2^D),Nat.add_mul E C,Nat.mul_add (2^k)] at cover
  rw [Nat.pow_add,Nat.mul_comm (2^k),Nat.mul_assoc (2^D) (2^k) (C*Q H)]
  omega

def Paid (H C k x y a b P : Nat) :=
  k*base H*miss x y a b k ≤ 2^k*(P+C*Q H)

theorem split_bill {H C k x y a b w P R : Nat}
    (i : Paid H C k (step x) (step y) (a+x%2) (b+y%2) P)
    (j : Paid H C k (step (x+3^a)) (step (y+3^b)) (a+(x+3^a)%2) (b+(y+3^b)%2) R)
    (l : P+R+2*base H ≤ 2*price H (b-a) x y w) :
    Bill H C (k+1) x y a b w := by
  unfold Paid at i j
  have t := Nat.add_le_add i j
  rw [← Nat.mul_add,← divide,← Nat.mul_add] at t
  have u := Nat.mul_le_mul_left (base H) (bounded x y a b (k+1))
  unfold Bill
  rw [Nat.succ_mul,Nat.add_mul]
  apply Nat.le_trans (Nat.add_le_add t u)
  rw [Nat.pow_succ,Nat.mul_left_comm (base H),← Nat.mul_add,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem away {H C k x y a b w : Nat} (prev : All H C k) (lt : a<b)
    (l : b-a<H) (h : Fits x y (b-a) w) : Bill H C (k+1) x y a b w := by
  have pay (u v : Nat) (g : Fits u v (b-a) w) :
      Paid H C k (step u) (step v) (a+u%2) (b+v%2)
        (price H (b+v%2-(a+u%2)) (step u) (step v) (charge (u%2) w)) :=
    prev _ _ _ _ _ (by omega) (step_fit g (by omega))
  have g := shift_fit (Nat.le_of_lt lt) h 1
  simp only [Nat.mul_one] at g
  apply split_bill (pay x y h) (pay _ _ g)
  rw [shift,shift]
  by_cases eq : x%2=y%2
  · have r := tick (H:=b-a) lt (by omega) eq
    rw [show b+y%2-(a+x%2)=b-a by omega,show b+(1-y%2)-(a+(1-x%2))=b-a by omega]
    by_cases q : x%2=0
    · rw [q]; exact flat_price _ _ _ _ _ _ _ _ _ r
    rw [show x%2=1 by omega,Nat.add_comm (price ..)]
    apply flat_price
    rw [Nat.add_comm (lag ..)]
    exact r
  obtain ⟨d,e⟩ : ∃ d, b-a=d+1 := ⟨b-a-1,by omega⟩
  rw [e]
  by_cases q : x%2=0
  · rw [show b+y%2-(a+x%2)=d+2 by omega,show b+(1-y%2)-(a+(1-x%2))=d by omega,q]
    exact jump_price (by omega) ..
  rw [show b+y%2-(a+x%2)=d by omega,show b+(1-y%2)-(a+(1-x%2))=d+2 by omega,
    show x%2=1 by omega,Nat.add_comm (price ..)]
  exact jump_price (by omega) ..

theorem wide {H C k x y a w : Nat} (prev : All H C k) (p : 0<H)
    (l : cutoff ≤ w) (h : Fits x y 0 w) : Bill H C (k+1) x y a a w := by
  have pay (u v : Nat) (g : Fits u v 0 w) :
      ∃ d m n z, d ≤ 1 ∧ z ≤ charge (u%2) w ∧
        Paid H C k (step u) (step v) (a+u%2) (a+v%2) (price H d m n z) := by
    by_cases q : u%2 ≤ v%2
    · exact ⟨a+v%2-(a+u%2),_,_,_,by omega,Nat.le_refl _,
        prev _ _ _ _ _ (by omega) (step_fit g (by omega))⟩
    refine ⟨a+u%2-(a+v%2),step v,step u,charge (v%2) w,by omega,?_,?_⟩
    · rw [show v%2=0 by omega,show u%2=1 by omega]
      simp [charge]; omega
    unfold Paid
    rw [symm]
    exact prev _ _ _ _ _ (by omega) (step_fit (flip_fit g) (by omega))
  obtain ⟨d,m,n,i,r,f,t⟩ := pay x y h
  have g : Fits (x+3^a) (y+3^a) 0 w := by
    simp only [Fits,Nat.pow_zero,Nat.one_mul] at h ⊢
    omega
  obtain ⟨e,u,v,j,s,b,z⟩ := pay _ _ g
  apply split_bill t z
  rw [Nat.sub_self]
  apply large p l r s
  rw [shift] at b
  by_cases q : x%2=0
  · rw [q] at b f
    simp [charge] at b f; omega
  rw [show x%2=1 by omega] at b f
  simp [charge] at b f; omega

theorem main_bound {H C R D : Nat} (big : cutoff ≤ R) (len : D=2*R^2+3)
    (dh : D ≤ H) (budget : 2^D*(expense R D+D) ≤ C)
    (k : Nat) (time : k ≤ duration H) : All H C k := by
  have p : 0<H := by omega
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases small : k ≤ C
    · exact initial p small
    have d : D ≤ k := by
      have := Nat.le_mul_of_pos_left (expense R D+D) (Nat.pow_pos (by decide : 0<2) (n:=D))
      omega
    intro x y a b w l h
    by_cases top : H ≤ b-a
    · unfold Bill
      rw [Nat.mul_comm _ (miss ..)]
      have := Nat.le_trans (Nat.mul_le_mul_right (base H) time) (barrier top x y w)
      exact Nat.mul_le_mul (bounded ..) (Nat.le_trans this (Nat.le_add_right ..))
    have prev := ih (k-1) (by omega) (by omega)
    by_cases eq : a=b
    · subst b
      rw [Nat.sub_self] at h
      by_cases good : w ≤ R
      · have early := ih (k-D) (by omega) (by omega)
        have hit := small_chance x y a w R good h
        rw [← len] at hit
        have := restart p dh budget early hit h good
        rwa [Nat.sub_add_cancel d] at this
      have := wide (a:=a) prev p (by omega : cutoff ≤ w) h
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this
    have := away prev (by omega : a<b) (by omega) h
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at this

theorem rate {H C R D : Nat} (big : cutoff ≤ R) (len : D=2*R^2+3)
    (dh : D ≤ H) (budget : 2^D*(expense R D+D) ≤ C)
    (x y a b w : Nat) (l : a≤b) (u : b-a≤H) (h : Fits x y (b-a) w) :
    H*miss x y a b (duration H) ≤ 2^(duration H)*(1000000000+w+22*(b-a)+C) := by
  have p : 0<H := by omega
  have q := main_bound big len dh budget (duration H) (Nat.le_refl _) x y a b w l h
  have e := upper H (b-a) x y w p u
  unfold Bill at q
  have t := Nat.le_trans q (Nat.mul_le_mul_left _ (Nat.add_le_add_right e (C*Q H)))
  change _ ≤ _ * (_ * Q H + _) at t
  rw [← Nat.add_mul,← Nat.mul_assoc (2^(duration H))] at t
  refine Nat.le_of_mul_le_mul_right ?_ (show 0<Q H from Nat.mul_pos
    (Nat.mul_pos (by omega) p) (Nat.pow_pos (by decide)))
  have g : H*miss x y a b (duration H)*Q H =
      duration H*base H*miss x y a b (duration H) := by
    unfold Q scale duration; rw [Nat.pow_two]; ac_rfl
  rwa [g]

/-- Uniform in the location of both translates and the common slope. -/
theorem translates :
    ∃ C : Nat, ∀ H x y a w, x≤y → y≤x+w^2 →
      H*miss x y a a (duration H) ≤ 2^(duration H)*(w+C) := by
  let R := cutoff
  let D := 2*R^2+3
  let C := 2^D*(expense R D+D)
  refine ⟨1000000000+C+D,fun H x y a w l u => ?_⟩
  by_cases dh : D ≤ H
  · have fit : Fits x y (a-a) w := by simp [Fits]; omega
    have v := rate (R:=R) (Nat.le_refl _) rfl dh (Nat.le_refl C)
      x y a a w (by omega) (by omega) fit
    exact Nat.le_trans v (Nat.mul_le_mul_left _ (by omega))
  rw [Nat.mul_comm H]
  exact Nat.mul_le_mul (bounded ..) (by omega)

end Collatz.Coupling
