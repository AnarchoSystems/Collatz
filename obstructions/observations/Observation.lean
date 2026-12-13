import Collatz.Factors

namespace Collatz.Observation

/-- t transitions give t+1 observations of the binary order of magnitude. -/
def Same (t x y : Nat) := ∀ i≤t, (run x i).log2=(run y i).log2

theorem down {x : Nat} (p : 0<x) : (step x).log2 < x.log2 ↔ x%2=0 := by
  have ps := step_pos x p
  rw [Nat.log2_lt (Nat.ne_of_gt ps)]
  have l := Nat.log2_self_le (Nat.ne_of_gt p)
  have u : x<2^(x.log2+1) := Nat.lt_log2_self
  rw [Nat.pow_succ] at u
  unfold step; split <;> omega

theorem detects {x y t : Nat} (px : 0<x) (py : 0<y) (h : Same t x y) :
    Factors.block x t=Factors.block y t := by
  induction t generalizing x y with
  | zero => rfl
  | succ t ih =>
    have u : x.log2=y.log2 := h 0 (Nat.zero_le _)
    have v : (step x).log2=(step y).log2 := h 1 (by omega)
    have c := down px
    rw [u,v,down py] at c
    have e : x%2=y%2 := by omega
    rw [Factors.block,Factors.block,e,
      ih (step_pos x px) (step_pos y py) (fun i l => h (i+1) (by omega))]

theorem residue {x y t : Nat} (px : 0<x) (py : 0<y) (h : Same t x y) :
    x%2^t=y%2^t := by
  have aux {a b : Nat} (l : a≤b) (e : Factors.block a t=Factors.block b t) :
      a%2^t=b%2^t := by
    obtain ⟨j,d⟩ := Factors.divides l e
    rw [show b=a+2^t*j by omega,Nat.add_mul_mod_self_left]
  rcases Nat.le_total x y with l|l
  · exact aux l (detects px py h)
  exact (aux l (detects px py h).symm).symm

theorem isolate {x y t : Nat} (px : 0<x) (py : 0<y) (h : Same t x y)
    (bound : x.log2≤t) : x=y := by
  have e : x.log2=y.log2 := h 0 (Nat.zero_le _)
  have l := (Nat.log2_eq_iff (Nat.ne_of_gt px)).mp rfl
  have u := (Nat.log2_eq_iff (Nat.ne_of_gt py)).mp e.symm
  have b := Nat.pow_le_pow_right (by decide : 0<2) bound
  rw [Nat.pow_succ] at l u
  have z := detects px py h
  rcases Nat.lt_trichotomy x y with g|g|g
  · have := Nat.le_of_dvd (by omega : 0<y-x) (Factors.divides (by omega) z); omega
  · exact g
  have := Nat.le_of_dvd (by omega : 0<x-y) (Factors.divides (by omega) z.symm); omega

theorem weaken {x y t i : Nat} (eq : x%2^t=y%2^t) (l : i≤t) :
    x%2^i=y%2^i := by
  have d := Nat.pow_dvd_pow 2 l
  rw [← Nat.mod_mod_of_dvd x d,eq,Nat.mod_mod_of_dvd y d]

theorem extension (r j k : Nat) : odds (r+2^k*j) k=odds r k := by
  induction k generalizing r j with
  | zero => rfl
  | succ k ih =>
    have e : step (r+2^(k+1)*j)=step r+2^k*(3^(r%2)*j) := by
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (2^k)]
      unfold step; split <;> split
      · rw [show r%2=0 by omega]; omega
      · omega
      · omega
      rw [show r%2=1 by omega]; omega
    rw [odds,odds,e,ih,Nat.pow_succ',Nat.mul_assoc]
    have m : (r+2*(2^k*j))%2=r%2 := by omega
    rw [m]

theorem weight (x k : Nat) : odds x k=odds (x%2^k) k := by
  exact (congrArg (fun z => odds z k) (Nat.mod_add_div x (2^k))).symm.trans (extension ..)

theorem highScale {r a b : Nat} (u : r<2^b) (p : 0<a) :
    (r+a*2^b).log2 = a.log2+b := by
  have v := Nat.mul_pos p (Nat.two_pow_pos b)
  apply (Nat.log2_eq_iff (by omega : r+a*2^b≠0)).mpr
  obtain ⟨l,h⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt p)).mp rfl
  rw [Nat.add_right_comm a.log2 b 1,Nat.pow_add,Nat.pow_add 2 (a.log2+1)]
  have := Nat.mul_le_mul_right (2^b) l
  have g := Nat.mul_le_mul_right (2^b) h
  rw [Nat.succ_mul] at g
  omega

theorem liftScale {x i L : Nat} (v : i≤L) (u : run x i<2^(L-i)) :
    (run (x+2^L) i).log2=(3^odds x i).log2+(L-i) := by
  have h : 2^L=2^i*2^(L-i) := by rw [← Nat.pow_add,Nat.add_sub_of_le v]
  rw [h,affine]
  exact highScale u (Nat.pow_pos (by decide))

theorem twins {x y t : Nat} (eq : x%2^t=y%2^t) (k : Nat) :
    ∃ L≥k, Same t (x+2^L) (y+2^L) := by
  let m := pmax x t+pmax y t
  let L := k+t+m
  refine ⟨L,by unfold L; omega,fun i l => ?_⟩
  have b : m<2^(L-i) := Nat.lt_of_le_of_lt (by unfold L; omega) Nat.lt_two_pow_self
  have u := pmax_ge x t i l
  have v := pmax_ge y t i l
  have le : i≤L := by unfold L; omega
  rw [liftScale le (by unfold m at b; omega : run x i<2^(L-i)),
      liftScale le (by unfold m at b; omega : run y i<2^(L-i)),
      weight x,weight y,weaken eq l]

/-- Every common observable of the two quotients factors through
the smaller of the residue depth and the number of transitions. -/
theorem common {α : Sort _} {k t : Nat} (f : Nat → α)
    (low : ∀ x y, 0<x → 0<y → x%2^k=y%2^k → f x=f y)
    (high : ∀ x y, 0<x → 0<y → Same t x y → f x=f y)
    {x y : Nat} (px : 0<x) (py : 0<y) (eq : x%2^(min k t)=y%2^(min k t)) :
    f x=f y := by
  rcases Nat.le_total k t with l|l
  · rw [Nat.min_eq_left l] at eq
    exact low _ _ px py eq
  rw [Nat.min_eq_right l] at eq
  obtain ⟨L,u,h⟩ := twins eq k
  have := Nat.two_pow_pos L
  have keep (z : Nat) (p : 0<z) : f (z+2^L)=f z := by
    apply low _ _ (by omega) p
    obtain ⟨a,e⟩ := Nat.pow_dvd_pow 2 u
    rw [e,Nat.add_mul_mod_self_left]
  exact (keep x px).symm.trans ((high _ _ (by omega) (by omega) h).trans (keep y py))

theorem shared (k t : Nat) :
    (∀ x y : Nat, x%2^k=y%2^k → x%2^(min k t)=y%2^(min k t)) ∧
    (∀ x y : Nat, 0<x → 0<y → Same t x y → x%2^(min k t)=y%2^(min k t)) :=
  ⟨fun _ _ h => weaken h (Nat.min_le_left ..),
    fun _ _ px py h => weaken (residue px py h) (Nat.min_le_right ..)⟩

/-- An exact deterministic factor retaining binary magnitude must
separate all positive integer states. -/
theorem faithful {α : Type _} (obs : Nat → α) (next : α → α) (read : α → Nat)
    (update : ∀ x, 0<x → obs (step x)=next (obs x))
    (dec : ∀ x, 0<x → read (obs x)=x.log2)
    {x y : Nat} (px : 0<x) (py : 0<y) (eq : obs x=obs y) : x=y := by
  apply isolate px py (t:=x.log2) _ (Nat.le_refl _)
  intro i _
  clear ‹i≤x.log2›
  induction i generalizing x y with
  | zero => change x.log2=y.log2; rw [← dec x px,← dec y py,eq]
  | succ i ih =>
    exact ih (step_pos x px) (step_pos y py) (by rw [update x px,update y py,eq])

theorem order {x y t : Nat} (l : x≤y) (eq : x%2^t=y%2^t) :
    run x t≤run y t ∧ (y<2*x → run y t<2*run x t) := by
  obtain ⟨a,b,e⟩ := Nat.mod_eq_mod_iff.mp eq
  have v : b≤a := by
    apply Nat.le_of_not_gt
    intro g
    have := Nat.mul_lt_mul_of_pos_right g (Nat.two_pow_pos t)
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le v
  rw [Nat.add_mul,Nat.mul_comm j] at e
  have h : y=x+2^t*j := by omega
  rw [h,affine]
  refine ⟨by omega,fun d => ?_⟩
  obtain ⟨c,f,_⟩ := cycle_eq x t
  have m := Nat.mul_lt_mul_of_pos_left (show 2^t*j<x by omega)
    (Nat.pow_pos (by decide : 0<3) : 0<3^odds x t)
  rw [Nat.mul_left_comm] at m
  have := Nat.lt_of_mul_lt_mul_left
    (show 2^t*(3^odds x t*j)<2^t*run x t by omega)
  omega

def area (x : Nat) : Nat → Nat
  | 0 => x.log2
  | t+1 => area x t + (run x (t+1)).log2

theorem mono {x y t : Nat} (px : 0<x) (l : x≤y) (eq : x%2^t=y%2^t) :
    (run x t).log2 ≤ (run y t).log2 := by
  have p := run_pos x t px
  have u := (order l eq).1
  exact (Nat.le_log2 (by omega : run y t≠0)).mpr
    (Nat.le_trans (Nat.log2_self_le (Nat.ne_of_gt p)) u)

theorem compare {x y t : Nat} (px : 0<x) (l : x≤y) (eq : x%2^t=y%2^t) :
    area x t≤area y t ∧ (area x t=area y t → Same t x y) ∧
    (x.log2=y.log2 → area y t≤area x t+t) := by
  induction t with
  | zero =>
    have h : x.log2≤y.log2 := mono px l eq
    simp only [area]
    exact ⟨h,fun e i hi => by rw [show i=0 by omega]; exact e,by omega⟩
  | succ t ih =>
    obtain ⟨a,b,c⟩ := ih (weaken eq (by omega))
    have v := mono px l eq
    rw [area,area]
    refine ⟨by omega,fun e i u => ?_,fun h => ?_⟩
    · rcases Nat.eq_or_lt_of_le u with rfl|g
      · omega
      exact b (by omega) _ (by omega)
    have m := Nat.log2_self_le (Nat.ne_of_gt px)
    have q : y<2^(y.log2+1) := Nat.lt_log2_self
    rw [← h,Nat.pow_succ] at q
    have g := (order l eq).2 (by omega)
    have z := (Nat.log2_lt (Nat.ne_of_gt (run_pos y (t+1) (by omega)))).mpr
      (show run y (t+1)<2^((run x (t+1)).log2+1+1) by
        rw [Nat.pow_succ]
        have := Nat.lt_log2_self (n:=run x (t+1))
        omega)
    have := c h
    omega

theorem exact_code {x y t : Nat} (px : 0<x) (py : 0<y) :
    Same t x y ↔ x%2^t=y%2^t ∧ area x t=area y t := by
  constructor
  · intro h
    refine ⟨residue px py h,?_⟩
    clear px py
    induction t with
    | zero => exact h 0 (by decide)
    | succ t ih =>
      rw [area,area,ih (fun i l => h i (by omega)),h (t+1) (by omega)]
  rintro ⟨e,g⟩
  rcases Nat.le_total x y with l|l
  · exact (compare px l e).2.1 g
  have v := (compare py l e.symm).2.1 g.symm
  exact fun i u => (v i u).symm

theorem interval {x y z t : Nat} (px : 0<x) (l : x≤y) (u : y≤z)
    (both : Same t x z) : Same t x y ↔ x%2^t=y%2^t := by
  have h := residue px (by omega) both
  refine ⟨residue px (by omega),fun e i r => ?_⟩
  have a := mono px l (weaken e r)
  have b := mono (by omega) u (weaken (e.symm.trans h) r)
  have := both i r
  omega

end Collatz.Observation
