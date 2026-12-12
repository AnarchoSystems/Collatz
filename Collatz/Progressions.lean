import Collatz.Growth

namespace Collatz.Progressions

-- Arithmetic on residues, using only Std.
def EqMod (q x y : Nat) := x%q = y%q

variable {q x y z u v : Nat}

theorem EqMod.refl (x : Nat) : EqMod q x x := rfl
theorem EqMod.symm (e : EqMod q x y) : EqMod q y x := Eq.symm e
theorem EqMod.trans (e : EqMod q x y) (f : EqMod q y z) : EqMod q x z := Eq.trans e f
theorem EqMod.add (e : EqMod q x y) (f : EqMod q u v) : EqMod q (x+u) (y+v) := by
  unfold EqMod at *
  rw [Nat.add_mod,Nat.add_mod y,e,f]
theorem EqMod.mul (e : EqMod q x y) (f : EqMod q u v) : EqMod q (x*u) (y*v) := by
  unfold EqMod at *
  rw [Nat.mul_mod,Nat.mul_mod y,e,f]
theorem EqMod.cancelAdd (e : EqMod q (x+u) (y+u)) : EqMod q x y := by
  obtain ⟨a,b,h⟩ := Nat.mod_eq_mod_iff.mp e
  exact Nat.mod_eq_mod_iff.mpr ⟨a,b,by omega⟩

theorem EqMod.diff (h : y ≤ x) : EqMod q x y ↔ q ∣ x-y := by
  constructor
  · intro e
    obtain ⟨a,b,w⟩ := Nat.mod_eq_mod_iff.mp e
    rw [show x-y = b*q-a*q by omega,← Nat.sub_mul]
    exact Nat.dvd_mul_left _ _
  · rintro ⟨a,e⟩
    exact Nat.mod_eq_mod_iff.mpr ⟨0,a,by rw [Nat.mul_comm a q]; omega⟩

theorem EqMod.cancelMul (e : EqMod q (u*x) (u*y)) (c : q.Coprime u) :
    EqMod q x y := by
  have aux {a b : Nat} (l : b ≤ a) (f : EqMod q (u*a) (u*b)) : EqMod q a b := by
    have d := (EqMod.diff (Nat.mul_le_mul_left u l)).mp f
    rw [← Nat.mul_sub] at d
    exact (EqMod.diff l).mpr (c.dvd_of_dvd_mul_left d)
  rcases Nat.le_total x y with h|h
  · exact (aux h e.symm).symm
  · exact aux h e

theorem EqMod.weaken (e : EqMod q x y) (h : u ∣ q) : EqMod u x y := by
  unfold EqMod at *
  rw [← Nat.mod_mod_of_dvd x h,← Nat.mod_mod_of_dvd y h,e]

theorem period (q a : Nat) (hq : 0 < q) (c : q.Coprime a) :
    ∃ t, 0 < t ∧ EqMod q (a^t) 1 := by
  obtain ⟨i,j,h,_,e⟩ := pigeon q (fun k => a^k%q) (fun k _ => Nat.le_of_lt (Nat.mod_lt _ hq))
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt h)
  refine ⟨t,by omega,EqMod.cancelMul (u := a^i) ?_ (c.pow_right i)⟩
  rw [← Nat.pow_add,Nat.mul_one]
  exact Eq.symm e

theorem unit2 (h : q%2 = 1) : q.Coprime 2 := by
  have a := Nat.gcd_dvd_left q 2
  have b := Nat.gcd_dvd_right q 2
  have l := Nat.le_of_dvd (by decide : 0 < 2) b
  rw [Nat.coprime_iff_gcd_eq_one]
  generalize q.gcd 2 = g at *
  match g with
  | 0 => simp at b
  | 1 => rfl
  | 2 => omega
  | g+3 => omega

theorem unit3 (h : q%3 ≠ 0) : q.Coprime 3 := by
  have a := Nat.gcd_dvd_left q 3
  have b := Nat.gcd_dvd_right q 3
  have l := Nat.le_of_dvd (by decide : 0 < 3) b
  rw [Nat.coprime_iff_gcd_eq_one]
  generalize q.gcd 3 = g at *
  match g with
  | 0 => simp at b
  | 1 => rfl
  | 2 => omega
  | 3 => omega
  | g+4 => omega

-- A power that moves exactly one ternary digit and fixes lower digits.
def Jump (d : Nat) := ∃ h u : Nat, 0 < h ∧ u%3 ≠ 0 ∧ 2^h = 1+d*u

theorem cube {d : Nat} (hd : 3 ∣ d) (jump : Jump d) : Jump (d*3) := by
  obtain ⟨h,u,hp,hu,e⟩ := jump
  obtain ⟨v,rfl⟩ := hd
  refine ⟨h*3,u+3*(v*u^2+v^2*u^3),by omega,by omega,?_⟩
  rw [Nat.pow_mul,e]
  grind

theorem pow_unit (a : Nat) : 2^a % 3 ≠ 0 := by
  induction a with
  | zero => decide
  | succ a ih => rw [Nat.pow_succ]; omega

theorem move_digit (a b c : Nat) (hc : c%3 ≠ 0) :
    ∃ j, j ≤ 2 ∧ EqMod 3 (a+j*c) b := by
  have table : ∀ a b c : Fin 3, c.val ≠ 0 → ∃ j : Fin 3,
      (a.val+j.val*c.val)%3 = b.val := by decide
  obtain ⟨j,e⟩ := table ⟨a%3,by omega⟩ ⟨b%3,by omega⟩ ⟨c%3,by omega⟩ hc
  refine ⟨j.val,by omega,?_⟩
  unfold EqMod
  rw [Nat.add_mod,Nat.mul_mod j.val,Nat.mod_eq_of_lt j.isLt,Nat.add_mod_mod]
  exact e

theorem one_digit {d : Nat} (hd : 3 ∣ d) (jump : Jump d) (hx : x%3 ≠ 0)
    (e : EqMod d x y) : ∃ t, EqMod (d*3) (2^t*x) y := by
  obtain ⟨h,u,_,hu,p⟩ := jump
  have hc : u*x%3 ≠ 0 := by
    rw [Nat.mul_mod]
    rcases (show u%3 = 1 ∨ u%3 = 2 by omega) with a|a <;>
      rcases (show x%3 = 1 ∨ x%3 = 2 by omega) with b|b <;> rw [a,b] <;> decide
  obtain ⟨j,l,f⟩ := move_digit (x/d) (y/d) (u*x) hc
  refine ⟨h*j,?_⟩
  rw [Nat.pow_mul,p]
  have first : EqMod (d*3) ((1+d*u)^j*x) (x+d*(j*(u*x))) := by
    match j with
    | 0 => simp [EqMod]
    | 1 => exact Nat.mod_eq_mod_iff.mpr ⟨0,0,by grind⟩
    | 2 =>
      obtain ⟨v,rfl⟩ := hd
      exact Nat.mod_eq_mod_iff.mpr ⟨0,v*u^2*x,by grind⟩
    | j+3 => omega
  apply first.trans
  obtain ⟨a,b,w⟩ := Nat.mod_eq_mod_iff.mp f
  apply Nat.mod_eq_mod_iff.mpr
  refine ⟨a,b,?_⟩
  have wx := Nat.mod_add_div x d
  have wy := Nat.mod_add_div y d
  unfold EqMod at e
  have r := congrArg (d * ·) w
  simp only [Nat.left_distrib] at r
  rw [show a*(d*3) = d*(a*3) by ac_rfl,show b*(d*3) = d*(b*3) by ac_rfl]
  omega

theorem lift_digits (k : Nat) {d : Nat} (hd : 3 ∣ d) (jump : Jump d) (hx : x%3 ≠ 0)
    (e : EqMod d x y) : ∃ t, EqMod (d*3^k) (2^t*x) y := by
  induction k generalizing d x with
  | zero => exact ⟨0,by simpa using e⟩
  | succ k ih =>
    obtain ⟨t,f⟩ := one_digit hd jump hx e
    have unit : 2^t*x%3 ≠ 0 := by
      intro r
      exact hx (Nat.mod_eq_zero_of_dvd
        (((unit3 (pow_unit t)).symm).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero r)))
    obtain ⟨a,b⟩ := ih (Nat.dvd_mul_left 3 d) (cube hd jump) unit f
    exact ⟨a+t,by rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_right_comm d,Nat.pow_add,Nat.mul_assoc (2^a)]; exact b⟩

theorem power_to_unit (w m y : Nat) (hm : m%3 ≠ 0) (hy : y%3 ≠ 0) :
    ∃ a, EqMod (3^w) (2^a*m) y := by
  obtain ⟨j,h⟩ : ∃ j, EqMod 3 (2^j*m) y := by
    by_cases h : m%3 = y%3
    · exact ⟨0,by simpa [EqMod]⟩
    · refine ⟨1,?_⟩
      unfold EqMod
      rw [Nat.mul_mod]
      rcases (show m%3 = 1 ∨ m%3 = 2 by omega) with a|a <;> rw [a] <;> omega
  have b : 2^j*m%3 ≠ 0 := by unfold EqMod at h; omega
  obtain ⟨t,e⟩ := lift_digits w (Nat.dvd_refl 3) ⟨2,1,by decide,by decide,rfl⟩ b h
  exact ⟨t+j,by rw [Nat.pow_add,Nat.mul_assoc]; exact e.weaken (Nat.dvd_mul_left _ _)⟩

theorem strip3 (n : Nat) (hn : 0 < n) :
    ∃ k q, q%3 ≠ 0 ∧ n = q*3^k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n%3 = 0
    · obtain ⟨k,q,h,f⟩ := ih (n/3) (by omega) (by omega)
      exact ⟨k+1,q,h,by rw [Nat.pow_succ,← Nat.mul_assoc,← f]; omega⟩
    · exact ⟨0,n,e,by simp⟩

theorem find_jump (q : Nat) (ho : q%2 = 1) :
    ∃ w, 0 < w ∧ Jump (q*3^w) := by
  have h : (q*3)%2 = 1 := by omega
  obtain ⟨t,ht,e⟩ := period (q*3) 2 (by omega) (unit2 h)
  have l : 1 < 2^t := Nat.lt_of_le_of_lt ht (Nat.lt_two_pow_self)
  obtain ⟨z,f⟩ := (EqMod.diff (Nat.le_of_lt l)).mp e
  have hz : 0 < z := by cases z with
    | zero => simp at f; omega
    | succ => omega
  obtain ⟨k,u,hu,rfl⟩ := strip3 z hz
  refine ⟨k+1,by omega,t,u,ht,hu,?_⟩
  rw [Nat.pow_succ,show q*(3^k*3)*u = q*3*(u*3^k) by ac_rfl,← f]
  omega

-- Missing means no uniform time bound suffices for the family of
-- targets. A single time bound may use different starts for each target.
def Missing (x d : Nat) (S : Nat → Prop) :=
  ∀ T, ∃ m, S m ∧ ∀ j t, t ≤ T → run (x+d*j) t ≠ m

variable {S : Nat → Prop} {d : Nat}

theorem Missing.shift (h : Missing x d S) (i : Nat) : Missing (x+d*i) d S := by
  intro T
  obtain ⟨m,s,r⟩ := h T
  refine ⟨m,s,fun j t ht => ?_⟩
  rw [Nat.add_assoc,← Nat.left_distrib]
  exact r _ _ ht

theorem Missing.image (h : Missing x d S) (t : Nat) :
    Missing (run x t) (d*3^(odds x t)) S := by
  intro T
  obtain ⟨m,s,r⟩ := h (t+T)
  refine ⟨m,s,fun j l hl => ?_⟩
  have a := r (2^t*j) (t+l) (by omega)
  rw [Nat.mul_left_comm,run_add,affine,Nat.mul_left_comm (3^_),← Nat.mul_assoc d] at a
  exact a

theorem Missing.forbids (h : Missing x d S) (hd : 0 < d) (ho : d%2 = 1)
    (all : ∀ m, S m → 0 < m ∧ ∃ a, EqMod d (2^a*m) x) : False := by
  obtain ⟨t,ht,p⟩ := period d 2 hd (unit2 ho)
  have aux (i : Nat) : EqMod d (2^(t*i)) 1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Nat.mul_succ,Nat.pow_add]; exact ih.mul p
  obtain ⟨m,s,miss⟩ := h (t*x+t)
  obtain ⟨hm,a,w⟩ := all m s
  have e : EqMod d (2^(a%t)*m) x := by
    have r := ((aux (a/t)).mul (EqMod.refl (2^(a%t)))).mul (EqMod.refl m)
    rw [← Nat.pow_add,Nat.div_add_mod,Nat.one_mul] at r
    exact r.symm.trans w
  generalize ha : a%t = i at e
  have hi := Nat.mod_lt a ht
  have f := ((aux x).mul (EqMod.refl (2^i*m))).trans (by rw [Nat.one_mul]; exact e)
  rw [← Nat.mul_assoc,← Nat.pow_add] at f
  have l : x ≤ 2^(t*x+i)*m := by
    have r := Nat.le_mul_of_pos_left x ht
    exact Nat.le_trans (show x ≤ t*x+i by omega)
      (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.le_mul_of_pos_right _ hm))
  obtain ⟨j,r⟩ := (EqMod.diff l).mp f
  apply miss j (t*x+i) (by omega)
  rw [← r,Nat.add_sub_of_le l]
  exact (fall _ _).1

theorem odd_step (x : Nat) (h : x%2 = 1) : 2*step x = 3*x+1 := by
  unfold step; split <;> omega

theorem Missing.pick (h : Missing x d S) (odd : d%2 = 1) (b : Nat) (l : b ≤ 1) :
    ∃ z, Missing z d S ∧ EqMod d z x ∧ z%2 = b := by
  by_cases f : x%2 = b
  · exact ⟨x,h,.refl _,f⟩
  · exact ⟨x+d*1,h.shift 1,Nat.add_mul_mod_self_left ..,by omega⟩

def Blocked (q : Nat) (S : Nat → Prop) (a : Nat) := ∃ x k, Missing x (q*3^k) S ∧ EqMod q x a

theorem Blocked.change (h : Blocked q S x) (e : EqMod q x y) : Blocked q S y := by
  obtain ⟨a,k,b,c⟩ := h
  exact ⟨a,k,b,c.trans e⟩

theorem Blocked.halve (h : Blocked q S x) (o : q%2 = 1) :
    ∃ y, Blocked q S y ∧ EqMod q (2*y) x := by
  obtain ⟨a,k,b,c⟩ := h
  have odd : q*3^k%2 = 1 := by rw [Nat.mul_mod,o,odd_pow]
  obtain ⟨z,f,g,e⟩ := b.pick odd 0 (by decide)
  have w := f.image 1
  simp [odds,run,e] at w
  refine ⟨step z,⟨step z,k,w,.refl _⟩,?_⟩
  rw [show 2*step z = z by unfold step; split <;> omega]
  exact (g.weaken (Nat.dvd_mul_right ..)).trans c

theorem Blocked.double (h : Blocked q S x) (o : q%2 = 1) : Blocked q S (2*x) := by
  have go (k : Nat) : ∃ y, Blocked q S y ∧ EqMod q (2^k*y) x := by
    induction k with
    | zero => exact ⟨x,h,by simp [EqMod]⟩
    | succ k ih =>
      obtain ⟨a,b,c⟩ := ih
      obtain ⟨y,d,e⟩ := b.halve o
      exact ⟨y,d,by rw [Nat.pow_succ,Nat.mul_assoc]; exact ((EqMod.refl _).mul e).trans c⟩
  obtain ⟨t,ht,p⟩ := period q 2 (by omega) (unit2 o)
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨y,b,c⟩ := go t
    have r := (EqMod.refl 2).mul c
    rw [← Nat.mul_assoc,Nat.mul_comm 2,← Nat.pow_succ] at r
    have s := p.symm.mul (EqMod.refl y)
    rw [Nat.one_mul] at s
    exact b.change (s.trans r)

theorem Blocked.triple (h : Blocked q S x) (o : q%2 = 1) : Blocked q S (3*x+1) := by
  obtain ⟨a,k,b,c⟩ := h
  have odd : q*3^k%2 = 1 := by rw [Nat.mul_mod,o,odd_pow]
  obtain ⟨z,f,g,e⟩ := b.pick odd 1 (by decide)
  have w := f.image 1
  simp [odds,run,e] at w
  have s : Blocked q S (step z) :=
    ⟨step z,k+1,by rw [Nat.pow_succ,← Nat.mul_assoc]; exact w,.refl _⟩
  have r := s.double o
  rw [odd_step _ e] at r
  exact r.change (((EqMod.refl 3).mul ((g.weaken (Nat.dvd_mul_right ..)).trans c)).add (.refl 1))

theorem Blocked.plusTwo (h : Blocked q S x) (o : q%2 = 1) : Blocked q S (3*x+2) := by
  obtain ⟨y,b,c⟩ := h.halve o
  apply ((b.triple o).double o).change
  rw [Nat.left_distrib,Nat.mul_one,Nat.mul_left_comm 2 3]
  exact ((EqMod.refl 3).mul c).add (.refl 2)

-- The maps 3x+1 and 3x+2 differ by one. Iterating the first around
-- its period and using the second on the final step gives translation.
theorem Blocked.succ (h : Blocked q S x) (o : q%2 = 1) (u : q%3 ≠ 0) :
    Blocked q S (x+1) := by
  have go (k : Nat) : ∃ y, Blocked q S y ∧ 2*y+1 = 3^k*(2*x+1) := by
    induction k with
    | zero => exact ⟨x,h,by simp⟩
    | succ k ih =>
      obtain ⟨a,b,c⟩ := ih
      refine ⟨_,b.triple o,?_⟩
      rw [Nat.pow_succ,Nat.mul_comm _ 3,Nat.mul_assoc,← c]
      omega
  obtain ⟨t,ht,p⟩ := period q 3 (by omega) (unit3 u)
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨y,b,c⟩ := go t
    have r := p.mul (EqMod.refl (2*x+1))
    rw [Nat.pow_succ,Nat.mul_comm _ 3,Nat.mul_assoc,← c,Nat.one_mul,
        show 3*(2*y+1) = 2*(3*y+1)+1 by omega] at r
    have e := r.cancelAdd.cancelMul (unit2 o)
    exact (b.plusTwo o).change (e.add (.refl 1))

theorem Blocked.all (h : Blocked q S x) (o : q%2 = 1) (u : q%3 ≠ 0) (a : Nat) :
    Blocked q S a := by
  have go (i : Nat) : Blocked q S (x+i) := by
    induction i with
    | zero => exact h
    | succ i ih => exact ih.succ o u
  have l : x ≤ a+q*x := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < q))
    (Nat.le_add_left ..)
  have w := go (a+q*x-x)
  rw [Nat.add_sub_of_le l] at w
  exact w.change (Nat.add_mul_mod_self_left ..)

-- Keep two progressions synchronized on their odd branches. Each step
-- increases the power of three on which their residues agree.
theorem Missing.track (h : Missing x (q*3^z) S) (o : q%2 = 1) (e : EqMod q x y)
    (w : Nat) (rise : ∀ i < w, run y i % 2 = 1) :
    ∃ a, Missing a (q*3^(z+w)) S ∧ EqMod (q*3^w) a (run y w) := by
  induction w generalizing z x y with
  | zero => exact ⟨x,h,by simpa [run] using e⟩
  | succ w ih =>
    obtain ⟨a,b,c⟩ := ih h e (fun i l => rise i (by omega))
    have odd : q*3^(z+w)%2 = 1 := by rw [Nat.mul_mod,o,odd_pow]
    obtain ⟨j,f,g,p⟩ := b.pick odd 1 (by decide)
    have r := f.image 1
    simp [odds,run,p] at r
    have d : q*3^w ∣ q*3^(z+w) :=
      Nat.mul_dvd_mul_left q (Nat.pow_dvd_pow _ (by omega))
    have t := (g.weaken d).trans c
    have s : EqMod (q*3^(w+1)) (3*j) (3*run y w) := by
      obtain ⟨a,b,l⟩ := Nat.mod_eq_mod_iff.mp t
      refine Nat.mod_eq_mod_iff.mpr ⟨a,b,?_⟩
      rw [Nat.pow_succ,← Nat.mul_assoc q, Nat.mul_comm (q*3^w) 3,
          Nat.mul_left_comm a 3,Nat.mul_left_comm b 3,← Nat.left_distrib,← Nat.left_distrib,l]
    refine ⟨step j,?_,?_⟩
    · rw [← Nat.add_assoc,Nat.pow_succ,← Nat.mul_assoc]
      exact r
    · rw [run_add,run,run]
      apply EqMod.cancelMul (u := 2) _ (unit2 (by rw [Nat.mul_mod,o,odd_pow]))
      rw [odd_step _ p,odd_step _ (rise w (by omega))]
      exact s.add (.refl 1)

theorem all_odd (w z i : Nat) (hz : 0 < z) (lt : i < w) :
    run (2^w*z-1) i % 2 = 1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  rw [Nat.pow_add,Nat.mul_assoc,(climb _ _ (Nat.mul_pos (Nat.pow_pos (by decide)) hz)).1]
  cases j with
  | zero => omega
  | succ j =>
    have hp : 0 < 3^i*(2^j*z) := Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.mul_pos (Nat.pow_pos (by decide)) hz)
    rw [Nat.pow_succ,Nat.mul_right_comm (2^j),← Nat.mul_assoc (3^i)]
    omega

theorem seed (m w : Nat) (hm : m%3 ≠ 0) :
    ∃ a y, run y w = 2^a*m ∧ ∀ i < w, run y i % 2 = 1 := by
  obtain ⟨a,e⟩ := power_to_unit w m (2*3^w-1) hm (by
    have hp : 0 < 3^w := Nat.pow_pos (by decide)
    cases w with
    | zero => decide
    | succ w => rw [Nat.pow_succ] at *; omega)
  have p := e.add (.refl 1)
  have hp : 0 < 3^w := Nat.pow_pos (by decide)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*3^w)] at p
  have d : 3^w ∣ 2^a*m+1 := Nat.dvd_of_mod_eq_zero
    (Eq.trans p (Nat.mul_mod_left ..))
  obtain ⟨z,f⟩ := d
  have hz : 0 < z := by
    cases z with
    | zero => simp at f
    | succ => omega
  refine ⟨a,2^w*z-1,?_,fun i => all_odd w z i hz⟩
  rw [(climb w z hz).1,← f,Nat.add_sub_cancel]

theorem no_block {m w : Nat} (o : q%2 = 1) (u : q%3 ≠ 0) (hm : m%3 ≠ 0)
    (hw : 0 < w) (jump : Jump (q*3^w)) (h : Blocked q (fun n => EqMod (q*3^w) n m) x) :
    False := by
  obtain ⟨a,y,r,rise⟩ := seed m w hm
  obtain ⟨z,k,f,e⟩ := h.all o u y
  obtain ⟨b,g,s⟩ := f.track o e w rise
  rw [r] at s
  have hd : 3 ∣ q*3^w := Nat.dvd_trans (Nat.pow_dvd_pow 3 hw) (Nat.dvd_mul_left ..)
  have odd : q*3^(k+w)%2 = 1 := by rw [Nat.mul_mod,o,odd_pow]
  apply g.forbids (by omega) odd
  intro n hn
  have un : n%3 ≠ 0 := by
    have f := EqMod.weaken hn hd
    unfold EqMod at f
    omega
  have unit : 2^a*n%3 ≠ 0 := by
    intro l
    exact un (Nat.mod_eq_zero_of_dvd
      ((unit3 (pow_unit a)).symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero l)))
  obtain ⟨t,c⟩ := lift_digits k hd jump unit (((EqMod.refl (2^a)).mul hn).trans s.symm)
  rw [Nat.mul_assoc q,← Nat.pow_add,Nat.add_comm w,← Nat.mul_assoc (2^t),← Nat.pow_add] at c
  exact ⟨by omega,_,c⟩

theorem family (x d q k w m : Nat) (i : Nat) (split : d = 2^i*(q*3^k))
    (o : q%2 = 1) (hu : q%3 ≠ 0) (hw : 0 < w) (jump : Jump (q*3^w)) (hm : m%3 ≠ 0) :
    ∃ T, ∀ n, EqMod (q*3^w) n m → ∃ j t, t ≤ T ∧ run (x+d*j) t = n := by
  subst d
  apply Classical.byContradiction
  intro no
  have b : Missing (run x i) (q*3^(k+odds x i)) (fun n => EqMod (q*3^w) n m) := by
    intro T
    apply Classical.byContradiction
    intro fail
    apply no
    refine ⟨i+T,fun n e => ?_⟩
    apply Classical.byContradiction
    intro bad
    apply fail
    refine ⟨n,e,fun j t ht f => ?_⟩
    apply bad
    refine ⟨j,i+t,by omega,?_⟩
    rw [Nat.mul_assoc,run_add,affine,Nat.mul_left_comm (3^_),← Nat.mul_assoc (q*3^k),
      Nat.mul_assoc q (3^k),← Nat.pow_add]
    exact f
  exact no_block o hu hm hw jump (x := run x i) ⟨_,_,b,.refl _⟩

theorem uniform_time (x d : Nat) (hd : 0 < d) :
    ∃ T, ∀ m : Nat, m%3 ≠ 0 → ∃ j t, t ≤ T ∧ run (x+d*j) t = m := by
  obtain ⟨i,r,ho,rfl⟩ := strip d hd
  obtain ⟨k,q,hu,rfl⟩ := strip3 r (by omega)
  have o : q%2 = 1 := by rw [Nat.mul_mod,odd_pow] at ho; omega
  obtain ⟨w,hw,jump⟩ := find_jump q o
  have aux (B : Nat) : ∃ T, ∀ m : Nat, m%3 ≠ 0 → m%(q*3^w) < B →
      ∃ j t, t ≤ T ∧ run (x+2^i*(q*3^k)*j) t = m := by
    induction B with
    | zero => exact ⟨0,fun _ _ l => False.elim (by omega)⟩
    | succ B ih =>
      obtain ⟨T,f⟩ := ih
      by_cases h : B%3 = 0
      · refine ⟨T,fun m u l => f m u ?_⟩
        have := Nat.mod_mod_of_dvd m (Nat.dvd_trans (Nat.pow_dvd_pow 3 hw) (Nat.dvd_mul_left (3^w) q))
        change m%(q*3^w)%3 = m%3 at this
        have ne : m%(q*3^w) ≠ B := by intro eq; rw [eq,h] at this; omega
        omega
      obtain ⟨U,g⟩ := family x _ q k w B i rfl o hu hw jump h
      refine ⟨T+U,fun m u l => ?_⟩
      by_cases b : m%(q*3^w) < B
      · obtain ⟨j,t,r,e⟩ := f m u b
        exact ⟨j,t,by omega,e⟩
      have e : EqMod (q*3^w) m B := by
        have a : m%(q*3^w) = B := by omega
        unfold EqMod
        rw [← a,Nat.mod_mod]
      obtain ⟨j,t,r,v⟩ := g m e
      exact ⟨j,t,by omega,v⟩
  obtain ⟨T,f⟩ := aux (q*3^w)
  exact ⟨T,fun m u => f m u (Nat.mod_lt _ (Nat.mul_pos (by omega) (Nat.pow_pos (by decide))))⟩

/-- Every arithmetic progression with positive difference contains
    a point that reaches the specified target, provided 3 does not divide it. -/
theorem reaches_target (x d m : Nat) (hd : 0 < d) (hm : m%3 ≠ 0) :
    ∃ j t, run (x+d*j) t = m := by
  obtain ⟨T,h⟩ := uniform_time x d hd
  obtain ⟨j,t,_,e⟩ := h m hm
  exact ⟨j,t,e⟩

theorem reaches_target_late (x d m B : Nat) (hd : 0 < d) (hm : m%3 ≠ 0) :
    ∃ j ≥ B, ∃ t, run (x+d*j) t = m := by
  obtain ⟨j,t,e⟩ := reaches_target (x+d*B) d m hd hm
  exact ⟨B+j,by omega,t,by rw [Nat.left_distrib,← Nat.add_assoc]; exact e⟩

theorem forward (n t : Nat) (h : ReachesOne n) : ReachesOne (run n t) := by
  induction t generalizing n with
  | zero => exact h
  | succ t ih =>
    apply ih
    cases h with
    | one => exact .back .one
    | back w => exact w

theorem one_progression (x d : Nat) (hd : 0 < d) :
    Conjecture ↔ ∃ B, ∀ j ≥ B, ReachesOne (x+d*j) := by
  constructor
  · intro yes
    refine ⟨1,fun j hj => yes _ ?_⟩
    have := Nat.mul_pos hd hj
    omega
  · rintro ⟨B,h⟩ n hn
    obtain ⟨i,u⟩ := reaches_unit n hn
    obtain ⟨j,l,t,e⟩ := reaches_target_late x d _ B hd u
    apply rewind n i
    rw [← e]
    exact forward _ t (h j l)

theorem mixed (no : ¬ Conjecture) (x d B : Nat) (hd : 0 < d) :
    (∃ j ≥ B, ReachesOne (x+d*j)) ∧ (∃ j ≥ B, ¬ ReachesOne (x+d*j)) := by
  obtain ⟨j,l,t,e⟩ := reaches_target_late x d 1 B hd (by decide)
  refine ⟨⟨j,l,rewind _ t (by rw [e]; exact .one)⟩,?_⟩
  apply Classical.byContradiction
  intro h
  exact no ((one_progression x d hd).mpr ⟨B,fun i hi =>
    Classical.byContradiction (fun f => h ⟨i,hi,f⟩)⟩)

end Collatz.Progressions
