import Collatz.Branch

namespace Collatz.Range
variable {x y m q : Nat}

def spikes (m x : Nat) := (List.finRange 65).filter fun i =>
  decide (run x i.val%2=1 ∧ 3005*m<1000*step (run x i.val))

theorem spikes_spec {i : Fin 65} :
    i∈spikes m x ↔ run x i.val%2=1 ∧ 3005*m<1000*step (run x i.val) := by
  simp [spikes,List.mem_finRange]

theorem floor_decode (large : 65536≤m)
    (h : ∀ i, m≤run x i) (g : ∀ i, m≤run y i) (r : Near x y)
    (e : mark m x=mark m y) (a : spikes m x=spikes m y) :
    Factors.block x 65=Factors.block y 65 := by
  apply Classical.byContradiction
  intro d
  obtain ⟨i,l,b,z⟩ := mismatch d
  have v := r.follow b
  have f : (run x i%2=1 ∧ 3005*m<1000*step (run x i)) ↔
      (run y i%2=1 ∧ 3005*m<1000*step (run y i)) := by
    simpa only [spikes_spec] using
      (show (⟨i,l⟩ : Fin 65)∈spikes m x ↔ ⟨i,l⟩∈spikes m y by rw [a])
  have u := h (i+1)
  have w := g (i+1)
  rw [run_add] at u w
  change m ≤ step (run x i) at u
  change m ≤ step (run y i) at w
  have both : Hot m (run x i) ∧ Hot m (run y i) := by
    unfold Near at v
    unfold Hot
    rcases Nat.mod_two_eq_zero_or_one (run x i) with k|k
    · have := even k
      have := odd (show run y i%2=1 by omega)
      omega
    have := odd k
    have := even (show run y i%2=0 by omega)
    omega
  rw [floor_read large h l both.1,floor_read large g l both.2] at e
  exact z e

/-- Zero terminates a block. Each position uses a one and seven data bits. -/
def pack (z : Nat) : List (Fin 65) → Nat
  | [] => 2*z
  | i::is => 1+2*i.val+256*pack z is

theorem unpack {s t : List (Fin 65)} (e : pack x s=pack y t) : s=t ∧ x=y := by
  induction s generalizing t with
  | nil => cases t <;> simp only [pack] at e <;> first | exact ⟨rfl,by omega⟩ | omega
  | cons i s ih =>
    cases t with
    | nil => rw [pack,pack] at e; omega
    | cons j t =>
      rw [pack,pack] at e
      have f : pack x s=pack y t := by omega
      have g : i=j := Fin.ext (by omega)
      obtain ⟨rfl,rfl⟩ := ih f
      rw [g]
      exact ⟨rfl,rfl⟩

theorem pack_lt (s : List (Fin 65)) (h : x<2^q) :
    pack x s < 2^(1+8*s.length+q) := by
  induction s with
  | nil =>
    simp only [pack,List.length_nil,Nat.mul_zero,Nat.add_zero,Nat.pow_add,Nat.pow_one]
    omega
  | cons i s ih =>
    rw [pack,List.length_cons,show 1+8*(s.length+1)+q=8+(1+8*s.length+q) by omega,
      Nat.pow_add]
    omega

def cost (m x : Nat) : Nat → Nat
  | 0 => 0
  | q+1 => (spikes m x).length + cost m (run x 65) q

noncomputable def encode (m x : Nat) : Nat → Nat
  | 0 => 0
  | q+1 => mark m x+2*pack (encode m (run x 65) q) (spikes m x)

theorem code_size (m x q : Nat) : encode m x q<2^(2*q+8*cost m x q) := by
  induction q generalizing x with
  | zero => simp [encode,cost]
  | succ q ih =>
    have u := pack_lt (spikes m x) (ih (run x 65))
    have := mark_lt m x
    rw [encode,cost,show 2*(q+1)+8*((spikes m x).length+cost m (run x 65) q)=
      1+(1+8*(spikes m x).length+(2*q+8*cost m (run x 65) q)) by omega,Nat.pow_add 2 1]
    omega

theorem decode (large : 65536≤m)
    (h : ∀ i, m≤run x i) (g : ∀ i, m≤run y i) (r : Near x y)
    (e : encode m x q=encode m y q) :
    Factors.block x (65*q)=Factors.block y (65*q) := by
  induction q generalizing x y with
  | zero => rfl
  | succ q ih =>
    rw [encode,encode] at e
    have := mark_lt m x
    have := mark_lt m y
    obtain ⟨a,b⟩ := unpack (s:=spikes m x) (t:=spikes m y)
      (x:=encode m (run x 65) q) (y:=encode m (run y 65) q) (by omega)
    have d := floor_decode large h g r (by omega) a
    rw [Nat.mul_succ,Nat.add_comm]
    exact join d (ih (fun i => by rw [← run_add]; exact h _)
      (fun i => by rw [← run_add]; exact g _) (r.follow d) b)


def Good (m q r x : Nat) : Bool := decide (1000*x≤3005*m ∧ cost m x q≤r)
noncomputable def ticket (m q x : Nat) := weight m x / m + 232*encode m x q

theorem collision {r : Nat} (large : 65536≤m) (l : m≤2^(65*q))
    (h : ∀ i, m≤run x i) (g : ∀ i, m≤run y i)
    (u : Good m q r x) (v : Good m q r y) (e : ticket m q x=ticket m q y) : x=y := by
  simp only [Good,decide_eq_true_eq] at u v
  have p : 0<m := by omega
  have a : m≤x := h 0
  have b : m≤y := g 0
  unfold ticket at e
  have k := congrArg (·%232) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bin_bound p a u.1),
    Nat.mod_eq_of_lt (bin_bound p b v.1)] at k
  rw [k] at e
  have z := Nat.eq_of_mul_eq_mul_left (by decide : 0<232) (Nat.add_left_cancel e)
  obtain ⟨i,j⟩ := nearby a b p k
  obtain ⟨i',j'⟩ := nearby b a p k.symm
  have f := decode large h g ⟨i,i'⟩ z
  rcases Nat.lt_trichotomy x y with s|s|s
  · have := Nat.le_of_dvd (by omega : 0<y-x) (Factors.divides (Nat.le_of_lt s) f)
    omega
  · exact s
  have := Nat.le_of_dvd (by omega : 0<x-y) (Factors.divides (Nat.le_of_lt s) f.symm)
  omega

theorem population (large : 65536≤m) (l : m≤2^(65*q)) (r : Nat)
    (xs : List Nat) (f : xs.Nodup) (h : ∀ x∈xs, ∀ i, m≤run x i) :
    (xs.filter (Good m q r)).length ≤ 232*2^(2*q+8*r) := by
  let ys := xs.filter (Good m q r)
  have d : (ys.map (ticket m q)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (f.filter _)
    intro x y a b ne e
    obtain ⟨i,u⟩ := List.mem_filter.mp a
    obtain ⟨j,v⟩ := List.mem_filter.mp b
    exact ne (collision large l (h x i) (h y j) u v e)
  have sub : ys.map (ticket m q) ⊆ List.range (232*2^(2*q+8*r)) := by
    intro z hz
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp hz
    obtain ⟨i,u⟩ := List.mem_filter.mp a
    simp only [Good,decide_eq_true_eq] at u
    have := bin_bound (by omega : 0<m) (show m≤x from h x i 0) u.1
    have := Nat.lt_of_lt_of_le (code_size m x q)
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 2*q+8*cost m x q≤2*q+8*r))
    apply List.mem_range.mpr
    unfold ticket
    omega
  simpa only [List.length_map,List.length_range,ys] using d.length_le_of_subset sub


def total (xs : List Nat) (f : Nat → Nat) := (xs.map f).sum
def high (m x : Nat) := if 3005*m<1000*x then 1 else 0
def states (x t : Nat) := (List.range t).map (run x)

variable {t : Nat}

theorem shift_total (ret : run x t=x) (f : Nat → Nat) (s : Nat) :
    total (states x t) (fun y => f (run y s))=total (states x t) f := by
  induction s with
  | zero => rfl
  | succ s ih =>
    let g (i : Nat) := f (run x (i+s))
    have h : ((List.range (t+1)).map g).sum = ((List.range t).map g).sum + g t := by
      rw [List.range_succ,List.map_append,List.sum_append]; simp
    rw [List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map] at h
    have e : g t=g 0 := by unfold g; rw [run_add,ret,Nat.zero_add]
    rw [e] at h
    rw [← ih]
    unfold total states
    rw [List.map_map,List.map_map]
    have eq : (fun y => f (run y (s+1))) ∘ run x = g ∘ Nat.succ := by
      funext i; simp only [Function.comp_apply,g,← run_add, Nat.succ_eq_add_one]
      rw [show i+(s+1)=i+1+s by omega]
    have eq' : (fun y => f (run y s)) ∘ run x = g := by
      funext i; simp only [Function.comp_apply,g,run_add]
    rw [eq,eq']
    omega

theorem add_total (xs : List Nat) (f g : Nat → Nat) :
    total xs (fun x => f x+g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons] at *
    omega

theorem le_total (xs : List Nat) (f g : Nat → Nat) (h : ∀ i, f i≤g i) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    unfold total at *
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h x) ih

theorem zero_sum (xs : List Nat) : (xs.map (fun _ => 0 : Nat → Nat)).sum = 0 := by
  induction xs <;> simp_all

theorem spike_total (ret : run x t=x) (m : Nat) :
    total (states x t) (fun y => (spikes m y).length) ≤ 65*total (states x t) (high m) := by
  let test (y : Nat) (i : Fin 65) :=
    decide (run y i.val%2=1 ∧ 3005*m<1000*step (run y i.val))
  suffices ∀ js : List (Fin 65), total (states x t) (fun y => (js.filter (test y)).length)
      ≤ js.length*total (states x t) (high m) by
    simpa only [List.length_finRange] using! this (List.finRange 65)
  intro js
  induction js with
  | nil => simp [total,zero_sum]
  | cons i js ih =>
    let g (y : Nat) := high m (run y (i.val+1))
    have a (y : Nat) : ((i::js).filter (test y)).length ≤
        g y + (js.filter (test y)).length := by
      rw [List.filter_cons]
      split
      · rename_i h
        simp only [test,decide_eq_true_eq] at h
        have e : g y = 1 := by
          unfold g high
          rw [run_add]
          exact ite_eq_left h.2
        rw [e,List.length_cons]; omega
      omega
    apply Nat.le_trans (le_total _ _ _ a)
    rw [add_total,List.length_cons,Nat.succ_mul, Nat.add_comm (_ * _)]
    unfold g
    rw [shift_total ret]
    exact Nat.add_le_add_left ih _

theorem cost_total (ret : run x t=x) (m q : Nat) :
    total (states x t) (fun y => cost m y q) ≤ 65*q*total (states x t) (high m) := by
  induction q with
  | zero => simp [total,cost,zero_sum]
  | succ q ih =>
    simp only [cost]
    rw [add_total,shift_total ret (fun y => cost m y q) 65,Nat.mul_succ,Nat.add_mul,Nat.add_comm (_ * _)]
    exact Nat.add_le_add (spike_total ret m) ih


theorem accounting (m q r : Nat) (xs : List Nat) :
    (r+1)*xs.length ≤ (r+1)*(xs.filter (Good m q r)).length +
      (r+1)*total xs (high m) + total xs (fun y => cost m y q) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    rw [List.filter_cons,List.length_cons,Nat.mul_succ]
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    split
    · rw [List.length_cons,Nat.mul_succ]; omega
    rename_i h
    simp only [Good,decide_eq_true_eq] at h
    rw [high]
    split
    · rw [Nat.mul_one]; omega
    omega

theorem excursions (large : 65536≤m) (l : m≤2^(65*q)) (r : Nat)
    (floor : ∀ i, m≤run x i) (ret : run x t=x) (fresh : Fresh x t) :
    (r+1)*t ≤ (r+1)*(232*2^(2*q+8*r)) +
      (r+1+65*q)*total (states x t) (high m) := by
  have f : (states x t).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j _ h a
    exact fresh i j a (List.mem_range.mp h)
  have p := population large l r (states x t) f (by
    intro y h i
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    rw [← run_add]; exact floor _)
  have e := accounting m q r (states x t)
  rw [show (states x t).length=t by simp [states]] at e
  apply Nat.le_trans e
  rw [Nat.add_mul (r+1) (65*q),← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ p) _) (cost_total ret m q)

theorem fraction (large : 65536≤m) (l : m≤2^(65*q))
    (floor : ∀ i, m≤run x i) (ret : run x t=x) (fresh : Fresh x t)
    (room : 464*2^(3*q) ≤ t) :
    t ≤ 1042*total (states x t) (high m) := by
  let r := q/8
  let H := total (states x t) (high m)
  have b := excursions large l r floor ret fresh
  have y := Nat.pow_le_pow_right (by decide : 0<2)
    (show 2*q+8*r≤3*q by unfold r; omega)
  have u := Nat.mul_le_mul_left (r+1) (show 2*(232*2^(2*q+8*r))≤t by omega)
  have w := Nat.mul_le_mul_right H (show r+1+65*q≤521*(r+1) by unfold r; omega)
  rw [Nat.mul_left_comm] at u
  rw [Nat.mul_assoc] at w
  apply Nat.le_of_mul_le_mul_left _ (show 0<r+1 by omega)
  rw [Nat.mul_left_comm (r+1) 1042]
  unfold H at w
  omega

end Collatz.Range
