import Collatz.Core

/-!
For a trajectory without repetitions, bound the accumulated correction to
the linear multiplier 3^o/2^t. After the first odd step, every odd input
is 1 or 5 modulo 6. In sorted order these inputs occupy slots spaced
at least three, after a shift of two or three units. The ninth powers telescope.

The stronger estimate uses the weight sum from Core.lean. Distinct
orbit points with distinct futures cannot all shrink into the same small
interval. The resulting visit bound makes the corrections summable over
dyadic shells. The numerical constants are chosen for the integer proofs.

Main results:
* visit_bound controls the number of visits below a power of two.
* multiplier_diverges forces the multiplier to tend to infinity on an
  orbit without repetitions.
* bounded_iff_contracts characterizes boundedness by prefix contraction.
* cycle_tail bounds a primitive cycle's multiplier using its minimum.
* obstruction describes two remaining ways the conjecture could fail.
  Neither Runaway nor Loop has been excluded.

Run lake build Collatz.Growth to check this module.
-/
namespace Collatz

def slot (x : Nat) := if x % 6 = 1 then x-2 else x-3

def eligible (x : Nat) := 5 ≤ x ∧ x%2 = 1 ∧ x%3 ≠ 0

theorem spacing {x y : Nat} (hx : eligible x) (hy : eligible y) (lt : x < y) :
    slot x + 3 ≤ slot y := by
  have residues (z : Nat) (hz : eligible z) : z%6 = 1 ∨ z%6 = 5 := by
    have a := Nat.mod_mod_of_dvd z (by decide : 2 ∣ 6)
    have b := Nat.mod_mod_of_dvd z (by decide : 3 ∣ 6)
    unfold eligible at hz
    have c := Nat.mod_lt z (by decide : 0 < 6)
    generalize z%6 = u at a b c ⊢; omega
  have ax := residues x hx
  have ay := residues y hy
  unfold eligible at *
  unfold slot
  split <;> split <;> omega

theorem correction (x b : Nat) (hx : eligible x) (hb : b ≤ slot x) :
    (3*x+1)^9*b ≤ (3*x)^9*(b+3) := by
  have h : b+2 ≤ x := by
    unfold eligible at hx
    unfold slot at hb
    split at hb <;> omega
  have base : (3*x+1)^9*(x-2) ≤ (3*x)^9*(x+1) := by
    obtain ⟨y,e⟩ := Nat.exists_eq_add_of_le (show 2 ≤ x by omega)
    rw [e,Nat.add_sub_cancel_left]
    grind
  have sub := Nat.mul_le_mul_right (x-2-b) (Nat.pow_le_pow_left (show 3*x ≤ 3*x+1 by omega) 9)
  rw [show x-2 = b+(x-2-b) by omega, show x+1 = b+3+(x-2-b) by omega, Nat.left_distrib, Nat.left_distrib] at base
  omega

def product (f : Nat → Nat) : List Nat → Nat
  | [] => 1
  | x :: xs => f x * product f xs

theorem product_perm (f : Nat → Nat) {xs ys : List Nat} (h : xs.Perm ys) :
    product f xs = product f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [product, ih]
  | swap => simp only [product]; ac_rfl
  | trans _ _ i j => exact i.trans j

def upper (x : Nat) := 3*x+1
def lower (x : Nat) := 3*x

theorem sorted_bound (xs : List Nat) (b : Nat) (hb : 0 < b)
    (ok : ∀ x ∈ xs, eligible x ∧ b ≤ slot x) (nd : xs.Nodup)
    (ord : xs.Pairwise (· ≤ ·)) :
    product upper xs ^ 9 * b ≤ product lower xs ^ 9 * (b + 3*xs.length) := by
  induction xs generalizing b with
  | nil => simp [product]
  | cons x xs ih =>
    obtain ⟨hx,hb'⟩ := ok x (by simp)
    obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨le,ord'⟩ := List.pairwise_cons.mp ord
    have tail := ih (b+3) (by omega) (by
      intro y hy
      have hy' := (ok y (by simp [hy])).1
      have d : x ≠ y := by intro e; exact ne (e.symm ▸ hy)
      exact ⟨hy',Nat.le_trans (Nat.add_le_add_right hb' 3)
        (spacing hx hy' (Nat.lt_of_le_of_ne (le y hy) d))⟩) nd' ord'
    have h := Nat.mul_le_mul (correction x b hx hb') tail
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b+3 by omega)
    rw [product,product,Nat.mul_pow,Nat.mul_pow,List.length_cons,
      show b+3*(xs.length+1) = b+3+3*xs.length by omega]
    unfold upper lower at h ⊢
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h ⊢
    exact h

theorem list_bound (xs : List Nat) (b : Nat) (hb : 0 < b)
    (ok : ∀ x ∈ xs, eligible x ∧ b ≤ slot x) (nd : xs.Nodup) :
    product upper xs ^ 9 * b ≤ product lower xs ^ 9 * (b + 3*xs.length) := by
  let cmp := fun a b : Nat => decide (a ≤ b)
  have p := List.mergeSort_perm xs cmp
  have ord := List.pairwise_mergeSort (le := cmp)
    (by simp [cmp]; intros; omega) (by simp [cmp]; intros; omega) xs
  have s := sorted_bound _ b hb (fun x hx => ok x (p.mem_iff.mp hx))
    (p.symm.nodup nd) (by simpa [cmp] using ord)
  rwa [product_perm _ p,product_perm _ p,p.length_eq] at s

def oddInputs (n : Nat) : Nat → List Nat
  | 0 => []
  | t+1 => if n%2 = 0 then oddInputs (step n) t else n :: oddInputs (step n) t

theorem inputs_spec (n t : Nat) :
    (oddInputs n t).length = odds n t ∧
    product upper (oddInputs n t) = upP n t ∧
    product lower (oddInputs n t) = 3^(odds n t) * odP n t := by
  induction t generalizing n with
  | zero => simp [oddInputs,product,odds,odP,upP]
  | succ t ih =>
    obtain ⟨len,hi,lo⟩ := ih (step n)
    by_cases h : n%2 = 0
    · simp [oddInputs,odds,odP,upP,h,len,hi,lo]
    · simp only [oddInputs,odds,odP,upP,Nat.one_ne_zero,ite_false,List.length_cons,product,len,hi,lo,
        show n%2 = 1 by omega, Nat.add_comm 1, Nat.pow_succ,upper,lower]
      exact ⟨trivial,trivial,by ac_rfl⟩

theorem mem_inputs {x n t : Nat} (h : x ∈ oddInputs n t) :
    x%2 = 1 ∧ ∃ i < t, run n i = x := by
  induction t generalizing n with
  | zero => simp [oddInputs] at h
  | succ t ih =>
    have tail (a : x ∈ oddInputs (step n) t) : x%2 = 1 ∧ ∃ i < t+1, run n i = x := by
      obtain ⟨ho,i,l,e⟩ := ih a
      exact ⟨ho,i+1,by omega,e⟩
    rw [oddInputs] at h
    split at h
    · exact tail h
    · rcases List.mem_cons.mp h with rfl | r
      · exact ⟨by omega,0,by omega,rfl⟩
      · exact tail r

def Fresh (n t : Nat) := ∀ i j, i < j → j < t → run n i ≠ run n j

theorem inputs_nodup (n t : Nat) (h : Fresh n t) : (oddInputs n t).Nodup := by
  induction t generalizing n with
  | zero => simp [oddInputs]
  | succ t ih =>
    have tail := ih (step n) (fun i j a b => h (i+1) (j+1) (by omega) (by omega))
    rw [oddInputs]
    split
    · exact tail
    · refine List.nodup_cons.mpr ⟨?_,tail⟩
      intro hx
      obtain ⟨_,i,l,e⟩ := mem_inputs hx
      exact h 0 (i+1) (by omega) (by omega) e.symm

theorem avoid_three (n i : Nat) (h : n%3 ≠ 0) : run n i % 3 ≠ 0 := by
  induction i generalizing n with
  | zero => exact h
  | succ i ih =>
    apply ih (step n)
    unfold step
    split <;> omega

/-- On a segment with no repetitions, the ninth power of the accumulated
    correction is at most 1 + 3*o/b, where o counts the odd inputs. -/
theorem growth_bound (n t b : Nat) (hb : 0 < b) (hn : 0 < n) (mod3 : n%3 ≠ 0)
    (fresh : Fresh n t) (floor : ∀ i < t, b+3 ≤ run n i) :
    (2^t * run n t)^9 * b ≤ (n * 3^(odds n t))^9 * (b + 3*odds n t) := by
  have ok : ∀ x ∈ oddInputs n t, eligible x ∧ b ≤ slot x := by
    intro x hx
    obtain ⟨o,i,l,rfl⟩ := mem_inputs hx
    have := floor i l
    exact ⟨⟨by omega,o,avoid_three n i mod3⟩,by unfold slot; split <;> omega⟩
  have p := list_bound _ _ hb ok (inputs_nodup n t fresh)
  obtain ⟨len,hi,lo⟩ := inputs_spec n t
  rw [len,hi,lo] at p
  have e := traj n t
  rw [Nat.mul_right_comm _ (evP n t),Nat.mul_right_comm n] at e
  have eq := Nat.eq_of_mul_eq_mul_right (evP_pos n t hn) e
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (odP_pos n t hn) (n := 9))
  rw [Nat.mul_right_comm _ b, ← Nat.mul_pow, eq]
  have h := Nat.mul_le_mul_left (n^9) p
  simp only [Nat.mul_pow,Nat.mul_comm,Nat.mul_left_comm] at h ⊢
  exact h

/- A second use of the weight estimate. For an injective orbit, small
   endpoints have limited capacity. Large endpoints use up weight. -/

theorem sum_total (xs : List Nat) (f : Nat → Nat) (m : Nat) (nd : xs.Nodup)
    (lt : ∀ x ∈ xs, x < m) : (xs.map f).sum ≤ total f 0 m := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ne,nd'⟩ := List.nodup_cons.mp nd
    let g := fun y => if y = x then 0 else f y
    have split (a : Nat) : total f 0 a = total g 0 a + if x < a then f x else 0 := by
      induction a with
      | zero => simp [total]
      | succ a i =>
        rw [total,total, i, Nat.zero_add]
        unfold g
        split <;> split <;> split <;> subst_vars <;> omega
    have e : xs.map g = xs.map f := List.map_inj_left.mpr (by
      intro y hy
      simp [g,show y ≠ x by intro h; exact ne (h ▸ hy)])
    have r := ih g nd' (fun y hy => lt y (by simp [hy]))
    rw [e] at r
    rw [split,ite_eq_left (lt x (by simp)),List.map_cons,List.sum_cons]
    omega

-- Distinct inputs have distinct endpoints after any common number of steps.
def Free (xs : List Nat) := ∀ k, (xs.map (fun x => run x k)).Nodup

theorem Free.nd {xs : List Nat} (h : Free xs) : xs.Nodup := by
  simpa [run] using h 0

theorem Free.filter {xs : List Nat} (h : Free xs) (p : Nat → Bool) : Free (xs.filter p) := by
  intro k
  exact List.pairwise_map.mpr ((List.pairwise_map.mp (h k)).filter p)

def High (x : Nat) := ∀ t, 8 ≤ run x t

theorem charge (x k : Nat) (high : High x) (lt : x < 2^k)
    (big : 200^k ≤ run x k * 101^k) :
    55^k * 101^k ≤ weight x k * 200^k := by
  have b := weight_bound x k (fun t _ => high t)
  have c := Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.le_of_lt lt))
  have a : (28^k)^2 * 200^k ≤ (weight x k)^2 * 2^k * 101^k := by
    exact Nat.le_trans (Nat.mul_le_mul_left _ big)
      (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ c)
  have d := Nat.pow_le_pow_left (show 55^2 * 101^3 * 2 ≤ 28^2 * 200^3 by decide) k
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n:=k))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 101) (n:=k))
  have h := Nat.mul_le_mul d a
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos
    (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 28) (n:=k)) (n:=2))
    (Nat.pow_pos (by decide : 0 < 200) (n:=k)))
  have swap (x i : Nat) : (x^i)^k = (x^k)^i := by rw [← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul]
  simp only [Nat.mul_pow,swap 55 2,swap 101 3,swap 28 2,swap 200 3,
    Nat.pow_succ _ 2,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h ⊢
  exact h

theorem split_length (xs : List Nat) (p : Nat → Bool) :
    xs.length = (xs.filter p).length + (xs.filter (fun x => !p x)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h] <;> omega

/-- At most 3*(200/101)^k orbit members below 2^k. -/
theorem visit_bound (xs : List Nat) (k : Nat) (f : Free xs)
    (ok : ∀ x ∈ xs, High x ∧ x < 2^k) :
    xs.length * 101^k ≤ 3 * 200^k := by
  let p := fun x => decide (200^k ≤ run x k * 101^k)
  let q := fun x => !p x
  have large (ys : List Nat) (sub : ys ⊆ xs) (big : ∀ x ∈ ys, p x = true) :
      55^k * (ys.length * 101^k) ≤ (ys.map (fun x => weight x k)).sum * 200^k := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      have a := ok x (sub (by simp))
      have c := charge x k a.1 a.2 (of_decide_eq_true (big x (by simp)))
      have d := ih (fun _ hy => sub (by simp [hy])) (fun y hy => big y (by simp [hy]))
      rw [List.length_cons,Nat.succ_mul,Nat.left_distrib,List.map_cons,List.sum_cons,
        Nat.right_distrib,Nat.add_comm]
      exact Nat.add_le_add c d
  have a := large (xs.filter p) (fun _ h => (List.mem_filter.mp h).1) (fun _ h => (List.mem_filter.mp h).2)
  have b := sum_total (xs.filter p) (fun x => weight x k) (2^k) (f.filter p).nd
    (fun x h => (ok x (List.mem_filter.mp h).1).2)
  rw [mass] at b
  have c := Nat.le_of_mul_le_mul_left (Nat.le_trans a (Nat.mul_le_mul_right _ b))
    (Nat.pow_pos (by decide))
  have pos : 0 < 101^k := Nat.pow_pos (by decide)
  have d := (f.filter q k).length_le_of_subset (l₂ := List.range (200^k / 101^k + 1)) (by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    have r := (List.mem_filter.mp hx).2
    simp [q,p] at r
    exact List.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le pos).mpr (by omega))))
  rw [List.length_map,List.length_range] at d
  have e := Nat.mul_le_mul_right (101^k) d
  rw [Nat.succ_mul] at e
  have g := Nat.div_mul_le_self (200^k) (101^k)
  have j := Nat.pow_le_pow_left (by decide : 101 ≤ 200) k
  rw [split_length xs p, Nat.right_distrib]
  unfold q at e
  omega

-- Each shell [2^k, 2^(k+1)) contributes a factor at most
-- 1 + 36*(100/101)^k to the ninth power of the correction.
theorem shell_bound (xs : List Nat) (k : Nat) (hk : 3 ≤ k) (f : Free xs)
    (ok : ∀ x ∈ xs, High x ∧ eligible x ∧ 2^k ≤ x ∧ x < 2^(k+1)) :
    product upper xs ^ 9 * 101^k ≤ product lower xs ^ 9 * (101^k + 36*100^k) := by
  have v := visit_bound xs (k+1) f (fun x hx => ⟨(ok x hx).1,(ok x hx).2.2.2⟩)
  rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc] at v
  have hp : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  let b := 2^k / 2
  have e : 2^k = b*2 := by
    cases k with
    | zero => omega
    | succ k => unfold b; rw [Nat.pow_succ]; omega
  have c := list_bound xs b (by omega) (by
    intro x hx
    obtain ⟨_,a,l,_⟩ := ok x hx
    exact ⟨a,by unfold slot; split <;> omega⟩) f.nd
  have d : 3*xs.length*101^k ≤ b*(36*100^k) := by
    rw [show 200^k = b*2*100^k by rw [← e, ← Nat.mul_pow]] at v
    rw [Nat.mul_assoc 3, Nat.mul_left_comm b]
    rw [Nat.mul_right_comm b] at v
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < b by omega)
  rw [Nat.mul_right_comm, Nat.mul_right_comm _ _ b]
  apply Nat.le_trans (Nat.mul_le_mul_right _ c)
  rw [Nat.mul_assoc,Nat.mul_assoc, Nat.right_distrib,Nat.left_distrib b]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left d _)

def reserve (k : Nat) := 101^k - 3636*100^k

set_option exponentiation.threshold 1000 in
theorem funded (k : Nat) (hk : 900 ≤ k) : 2*reserve k ≥ 101^k := by
  have h : 7272*100^k ≤ 101^k := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide +kernel) (Nat.pow_le_pow_left (by decide) _)
  unfold reserve
  omega

theorem budget (k : Nat) (hk : 900 ≤ k) :
    (101^k + 36*100^k) * reserve k * 101 ≤ 101^k * reserve (k+1) := by
  have a := funded k hk
  have b := funded (k+1) (by omega)
  have hp : 0 < 101^k := Nat.pow_pos (by decide)
  unfold reserve at *
  rw [Nat.pow_succ,Nat.pow_succ] at b ⊢
  generalize 101^k = x, 100^k = y at *
  have eq : x*101-3636*(y*100) = (x-3636*y)*101 + 3636*y := by omega
  rw [eq,Nat.right_distrib,Nat.left_distrib,Nat.right_distrib]
  apply Nat.add_le_add
  · exact Nat.le_of_eq (by ac_rfl)
  · rw [show 36*y*(x-3636*y)*101 = (x-3636*y)*(3636*y) by grind]
    exact Nat.mul_le_mul_right _ (by omega)

theorem split_product (xs : List Nat) (p : Nat → Bool) (g : Nat → Nat) :
    product g xs = product g (xs.filter p) * product g (xs.filter (fun x => !p x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,product,ih] <;> ac_rfl

theorem extend_bound (a b c d C k : Nat) (hk : 900 ≤ k)
    (lo : a*101^k ≤ b*C*reserve k) (hi : c*101^k ≤ d*(101^k + 36*100^k)) :
    a*c*101^(k+1) ≤ b*d*C*reserve (k+1) := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 101^k from Nat.pow_pos (by decide))
  rw [Nat.pow_succ]
  calc
    _ = (a*101^k)*(c*101^k)*101 := by ac_rfl
    _ ≤ (b*C*reserve k)*(d*(101^k + 36*100^k))*101 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul lo hi)
    _ = b*d*C*((101^k+36*100^k)*reserve k*101) := by ac_rfl
    _ ≤ _ := by
      rw [Nat.mul_right_comm (b*d*C),Nat.mul_assoc (b*d*C)]
      exact Nat.mul_le_mul_left _ (budget k hk)

def cap : Nat := 2 * (1+3*2^900)

theorem partial_bound (i : Nat) (xs : List Nat) (f : Free xs)
    (ok : ∀ x ∈ xs, High x ∧ eligible x ∧ x < 2^(900+i)) :
    product upper xs ^ 9 * 101^(900+i) ≤ product lower xs ^ 9 * cap * reserve (900+i) := by
  induction i generalizing xs with
  | zero =>
    have c := list_bound xs 1 (by decide) (by
      intro x hx
      have h := (ok x hx).2.1
      refine ⟨h,?_⟩
      unfold eligible at h
      unfold slot
      split <;> omega) f.nd
    have d := f.nd.length_le_of_subset (l₂ := List.range (2^(900+0)))
      (fun x hx => List.mem_range.mpr (ok x hx).2.2)
    rw [List.length_range] at d
    rw [Nat.mul_one] at c
    have e := Nat.le_trans c (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left 3 d) 1))
    have r := Nat.mul_le_mul e (funded (900+0) (by omega))
    unfold cap
    have assoc (a b c : Nat) : a*b*(2*c) = a*(2*b)*c := by ac_rfl
    rw [assoc] at r
    simp only [Nat.add_zero] at r ⊢
    exact r
  | succ i ih =>
    let p := fun x => decide (x < 2^(900+i))
    let q := fun x => !p x
    have lo := ih _ (f.filter p) (by
      intro x hx
      obtain ⟨a,b⟩ := List.mem_filter.mp hx
      exact ⟨(ok x a).1,(ok x a).2.1,of_decide_eq_true b⟩)
    have hi := shell_bound _ (900+i) (by omega) (f.filter q) (by
      intro x hx
      obtain ⟨a,b⟩ := List.mem_filter.mp hx
      simp [q,p] at b
      exact ⟨(ok x a).1,(ok x a).2.1,b,(ok x a).2.2⟩)
    rw [split_product xs p upper,split_product xs p lower,Nat.mul_pow,Nat.mul_pow]
    exact extend_bound _ _ _ _ _ (900+i) (by omega) lo hi

def Separate (n : Nat) := ∀ i j k, run n i ≠ run n j → run n (i+k) ≠ run n (j+k)

theorem free_inputs (n t : Nat) (s : Separate n) (fresh : Fresh n t) :
    Free (oddInputs n t) := by
  intro k
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (inputs_nodup n t fresh)
  intro x y hx hy ne
  obtain ⟨_,i,_,rfl⟩ := mem_inputs hx
  obtain ⟨_,j,_,rfl⟩ := mem_inputs hy
  rw [← run_add,← run_add]
  exact s i j k ne

theorem uniform (n t : Nat) (high : High n) (mod3 : n%3 ≠ 0)
    (s : Separate n) (fresh : Fresh n t) :
    (2^t * run n t)^9 ≤ (n * 3^(odds n t))^9 * cap := by
  let i := pmax n t
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 8) (high 0)
  have p := partial_bound i _ (free_inputs n t s fresh) (by
    intro x hx
    obtain ⟨ho,j,hj,rfl⟩ := mem_inputs hx
    refine ⟨fun k => ?_,⟨by have := high j; omega,ho,avoid_three n j mod3⟩,?_⟩
    · rw [← run_add]; exact high _
    · have h : run n j ≤ i := pmax_ge n t j (by omega)
      exact Nat.lt_of_le_of_lt (Nat.le_trans h (Nat.le_add_left _ 900)) (Nat.lt_two_pow_self))
  have b := Nat.le_of_mul_le_mul_right (Nat.le_trans p (Nat.mul_le_mul_left _
    (show reserve (900+i) ≤ 101^(900+i) from Nat.sub_le ..))) (Nat.pow_pos (by decide))
  obtain ⟨_,hi,lo⟩ := inputs_spec n t
  rw [hi,lo] at b
  have e := traj n t
  rw [Nat.mul_right_comm _ (evP n t),Nat.mul_right_comm n] at e
  have eq := Nat.eq_of_mul_eq_mul_right (evP_pos n t hn) e
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (odP_pos n t hn) (n := 9))
  rw [← Nat.mul_pow,eq]
  have h := Nat.mul_le_mul_left (n^9) b
  simp only [Nat.mul_pow,Nat.mul_comm,Nat.mul_left_comm] at h ⊢
  exact h

def Escapes (n : Nat) := ∀ i j, i < j → run n i ≠ run n j

theorem Escapes.sep {n : Nat} (h : Escapes n) : Separate n := by
  intro i j k ne
  rcases Nat.lt_trichotomy i j with l|e|g
  · exact h _ _ (by omega)
  · exact False.elim (ne (by rw [e]))
  · exact Ne.symm (h _ _ (by omega))

theorem Escapes.tail {n : Nat} (h : Escapes n) (i : Nat) : Escapes (run n i) := by
  intro a b l
  rw [← run_add, ← run_add]
  exact h _ _ (by omega)

theorem Escapes.high {n : Nat} (h : Escapes n) : High n := by
  intro t
  apply Nat.le_of_not_gt
  intro low
  have hn : 0 < n := by
    cases n with
    | zero => exact False.elim (h 0 1 (by decide) rfl)
    | succ => omega
  obtain ⟨i,e⟩ := hits _ (small _ (run_pos n t hn) low)
  apply h.tail t i (i+2) (by omega)
  rw [run_add,e]
  rfl

theorem Escapes.eventually {n : Nat} (h : Escapes n) (B : Nat) :
    ∃ a, ∀ t ≥ a, B ≤ run n t := by
  induction B with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨a,ha⟩ := ih
    by_cases hit : ∃ t, run n t = B
    · obtain ⟨t,e⟩ := hit
      refine ⟨a+t+1,fun j hj => ?_⟩
      have ne := h t j (by omega)
      have := ha j (by omega)
      omega
    · exact ⟨a,fun j hj => Nat.lt_of_le_of_ne (ha j hj) (fun e => hit ⟨j,e.symm⟩)⟩

theorem reaches_unit (n : Nat) (hn : 0 < n) : ∃ i, run n i % 3 ≠ 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n%2 = 0
    · have l : step n < n := by unfold step; split <;> omega
      obtain ⟨i,r⟩ := ih _ l (step_pos n hn)
      exact ⟨i+1,r⟩
    · refine ⟨1,?_⟩
      rw [run,run]
      unfold step
      split <;> omega

theorem Escapes.growth {n : Nat} (h : Escapes n) (m : n%3 ≠ 0) (B : Nat) :
    ∃ a, ∀ t ≥ a, B*2^t < 3^(odds n t) := by
  let C := (n*B)^9*cap
  obtain ⟨a,ha⟩ := h.eventually (C+1)
  refine ⟨a,fun t ht => Nat.lt_of_not_ge (fun bad => ?_)⟩
  have u := uniform n t h.high m h.sep (fun i j l _ => h i j l)
  have p := Nat.le_trans u (Nat.mul_le_mul_right cap
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left n bad) 9))
  rw [Nat.mul_pow, ← Nat.mul_assoc n B, Nat.mul_pow (n*B),
    Nat.mul_comm ((n*B)^9),Nat.mul_assoc] at p
  have q : run n t ^ 9 ≤ C := Nat.le_of_mul_le_mul_left p (Nat.pow_pos (Nat.pow_pos (by decide)))
  have r : run n t ≤ run n t ^ 9 := by simpa using Nat.pow_le_pow_right (show 0 < run n t by have := h.high t; omega) (by decide : 1 ≤ 9)
  have := ha t ht
  omega

/-- On every nonrepeating trajectory the parity multiplier tends to
    infinity, including at the troughs between record highs. -/
theorem multiplier_diverges (n : Nat) (h : Escapes n) (B : Nat) :
    ∃ a, ∀ t ≥ a, B*2^t < 3^(odds n t) := by
  have hn : 0 < n := by
    cases n with
    | zero => exact False.elim (h 0 1 (by decide) rfl)
    | succ => omega
  obtain ⟨i,m⟩ := reaches_unit n hn
  obtain ⟨a,ha⟩ := (h.tail i).growth m (B*2^i)
  refine ⟨i+a, fun t ht => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ t by omega)
  rw [odds_add,Nat.pow_add,Nat.pow_add,← Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (ha j (by omega)) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

/-- Coefficient contraction ignores the affine correction entirely. -/
def Contracts := ∀ n : Nat, 0 < n → ∃ t, 3^(odds n t) < 2^t

-- A divergent orbit would have arbitrarily late starting points from
-- which every nonempty prefix expands, even ignoring the +1 terms.
theorem expanding_suffix (n : Nat) (esc : Escapes n) :
    ∃ i, ∀ j, 0 < j → 2^j < 3^(odds (run n i) j) := by
  apply Classical.byContradiction
  intro no
  have chain (a : Nat) : ∃ t ≥ a, 3^(odds n t) ≤ 2^t := by
    induction a with
    | zero => exact ⟨0,Nat.zero_le _,Nat.le_refl 1⟩
    | succ a ih =>
      obtain ⟨t,ht,le⟩ := ih
      apply Classical.byContradiction
      intro fail
      apply no
      refine ⟨t,fun j hj => Nat.lt_of_not_ge (fun bad => ?_)⟩
      apply fail
      refine ⟨t+j,by omega,?_⟩
      rw [odds_add,Nat.pow_add,Nat.pow_add]
      exact Nat.mul_le_mul le bad
  obtain ⟨a,ha⟩ := multiplier_diverges n esc 1
  obtain ⟨t,ht,c⟩ := chain a
  have g := ha t ht
  omega

theorem repeat_bound (n i j : Nat) (lt : i < j) (eq : run n i = run n j) :
    ∃ B, ∀ t, run n t ≤ B := by
  refine ⟨pmax n j,fun t => ?_⟩
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t ≤ j
    · exact pmax_ge _ _ _ h
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ t by omega)
    rw [run_add,← eq,← run_add]
    exact ih _ (by omega)

theorem no_divergence_of_contracts (h : Contracts) : NoDivergence := by
  intro n
  apply Classical.byContradiction
  intro unbounded
  have esc : Escapes n := fun i j l e => unbounded (repeat_bound n i j l e)
  obtain ⟨i,hi⟩ := expanding_suffix n esc
  have pos : 0 < run n i := Nat.lt_of_lt_of_le (by decide : 0 < 8) (esc.high i)
  obtain ⟨j,l⟩ := h _ pos
  cases j with
  | zero => simp [odds] at l
  | succ j => exact Nat.not_lt_of_ge (Nat.le_of_lt l) (hi _ (by omega))

theorem cycle_odds (x k j : Nat) (e : run x k = x) :
    odds x (k*j) = odds x k * j := by
  induction j with
  | zero => simp [odds]
  | succ j ih => rw [Nat.mul_succ,odds_add,run_cycle _ _ _ e,ih,Nat.mul_succ]

theorem amplify (x y j : Nat) (lt : x < y) :
    (x+j)*x^j ≤ x*y^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc x (y^j)]
    apply Nat.le_trans _ (Nat.mul_le_mul_right y ih)
    rw [Nat.mul_left_comm, Nat.mul_right_comm (x+j),Nat.mul_comm _ (x^j)]
    apply Nat.mul_le_mul_left
    exact Nat.le_trans (show (x+(j+1))*x ≤ (x+j)*(x+1) by grind)
      (Nat.mul_le_mul_left _ lt)

theorem contracts_of_bounded (h : NoDivergence) : Contracts := by
  intro n hn
  obtain ⟨B,hB⟩ := h n
  obtain ⟨i,j,l,_,r⟩ := pigeon B (run n) (fun u _ => hB u)
  let k := j-i
  have e : run (run n i) k = run n i := by
    rw [← run_add,Nat.add_sub_of_le (Nat.le_of_lt l)]
    exact r.symm
  have lt := cycle_ratio _ k (run_pos n i hn) (by unfold k; omega) e
  let x := 3^(odds (run n i) k)
  let P := 3^(odds n i)
  let m := P*x
  have hx : 0 < x := Nat.pow_pos (by decide)
  refine ⟨i + k*m,?_⟩
  rw [odds_add,cycle_odds _ _ _ e,Nat.pow_add,Nat.pow_mul,Nat.pow_add,Nat.pow_mul 2 k m]
  apply Nat.lt_of_mul_lt_mul_left (a := x)
  calc
    _ = m*x^m := by unfold m P x; ac_rfl
    _ < (x+m)*x^m := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos hx)
    _ ≤ x*(2^k)^m := amplify x _ m lt
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

theorem bounded_iff_contracts : NoDivergence ↔ Contracts :=
  ⟨contracts_of_bounded,no_divergence_of_contracts⟩

/- Above a variable floor, the product estimate tends to one uniformly
   in the length. This also applies to a whole primitive cycle. -/
theorem tail_product (K i : Nat) (hk : 900 ≤ K) (xs : List Nat) (f : Free xs)
    (ok : ∀ x ∈ xs, High x ∧ eligible x ∧ 2^K ≤ x ∧ x < 2^(K+i)) :
    product upper xs ^ 9 * reserve K * 101^(K+i) ≤
      product lower xs ^ 9 * 101^K * reserve (K+i) := by
  induction i generalizing xs with
  | zero =>
    have e : xs = [] := by
      cases xs with
      | nil => rfl
      | cons x xs =>
        obtain ⟨_,_,a,b⟩ := ok x (by simp)
        exact False.elim (Nat.not_lt_of_ge a b)
    rw [e,Nat.add_zero,product,product]
    exact Nat.le_of_eq (by ac_rfl)
  | succ i ih =>
    let p := fun x => decide (x < 2^(K+i))
    let q := fun x => !p x
    have lo := ih _ (f.filter p) (by
      intro x hx
      obtain ⟨a,b⟩ := List.mem_filter.mp hx
      obtain ⟨c,d,e,_⟩ := ok x a
      exact ⟨c,d,e,of_decide_eq_true b⟩)
    have hi := shell_bound _ (K+i) (by omega) (f.filter q) (by
      intro x hx
      obtain ⟨a,b⟩ := List.mem_filter.mp hx
      simp [q,p] at b
      obtain ⟨c,d,_,e⟩ := ok x a
      exact ⟨c,d,b,e⟩)
    rw [split_product xs p upper,split_product xs p lower,Nat.mul_pow,Nat.mul_pow,
      Nat.mul_right_comm _ _ (reserve K)]
    exact extend_bound _ _ _ _ _ (K+i) (by omega) lo hi

theorem cycle_sep (n t : Nat) (ht : 0 < t) (e : run n t = n) : Separate n := by
  intro i j k ne eq
  have le : k ≤ t*k := Nat.le_mul_of_pos_left _ ht
  have back (a : Nat) : run (run n (a+k)) (t*k-k) = run n a := by
    rw [← run_add,Nat.add_assoc,Nat.add_sub_of_le le,Nat.add_comm,run_add,run_cycle _ _ _ e]
  exact ne ((back i).symm.trans (by rw [eq,back]))

theorem cycle_mod (n t : Nat) (hn : 0 < n) (ht : 0 < t) (e : run n t = n) :
    n%3 ≠ 0 := by
  obtain ⟨i,m⟩ := reaches_unit n hn
  have le : i ≤ t*i := Nat.le_mul_of_pos_left _ ht
  have h := avoid_three _ (t*i-i) m
  rwa [← run_add,Nat.add_sub_of_le le,run_cycle _ _ _ e] at h

theorem cycle_tail (n t K : Nat) (hk : 900 ≤ K) (ht : 0 < t) (e : run n t = n)
    (fresh : Fresh n t) (floor : ∀ i, 2^K ≤ run n i) :
    (2^t)^9 * reserve K ≤ (3^(odds n t))^9 * 101^K := by
  have high : High n := fun i => Nat.le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ K by omega)) (floor i)
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 8) (high 0)
  have mod3 := cycle_mod n t hn ht e
  let i := pmax n t
  have p := tail_product K i hk _ (free_inputs n t (cycle_sep n t ht e) fresh) (by
    intro x hx
    obtain ⟨ho,j,hj,rfl⟩ := mem_inputs hx
    refine ⟨fun k => ?_,⟨by have := high j; omega,ho,avoid_three n j mod3⟩,floor j,?_⟩
    · rw [← run_add]; exact high _
    · have h : run n j ≤ i := pmax_ge n t j (by omega)
      exact Nat.lt_of_le_of_lt (Nat.le_trans h (Nat.le_add_left _ K)) (Nat.lt_two_pow_self))
  have b := Nat.le_of_mul_le_mul_right (Nat.le_trans p (Nat.mul_le_mul_left _
    (show reserve (K+i) ≤ 101^(K+i) from Nat.sub_le ..))) (Nat.pow_pos (by decide))
  obtain ⟨_,hi,lo⟩ := inputs_spec n t
  rw [hi,lo] at b
  have eq := traj n t
  rw [e,Nat.mul_assoc (2^t),Nat.mul_comm (2^t),Nat.mul_assoc] at eq
  have q := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hn (evP_pos n t hn)) eq
  rw [← q,Nat.mul_pow,Nat.mul_pow,Nat.mul_right_comm _ _ (reserve K),
    Nat.mul_right_comm _ _ (101^K)] at b
  exact Nat.le_of_mul_le_mul_right b (Nat.pow_pos (odP_pos n t hn))


def Runaway := ∀ M : Nat, ∃ n ≥ M, n%3 ≠ 0 ∧ Escapes n ∧
  (∀ j, 0 < j → 2^j < 3^(odds n j)) ∧
  (∀ B : Nat, ∃ a, ∀ j ≥ a, B*2^j < 3^(odds n j))

theorem runaway_of_unbounded (u : ¬ NoDivergence) : Runaway := by
  have witness : ∃ n, Escapes n := by
    apply Classical.byContradiction
    intro no
    apply u
    intro n
    apply Classical.byContradiction
    intro h
    exact no ⟨n,fun i j l e => h (repeat_bound n i j l e)⟩
  obtain ⟨n,esc⟩ := witness
  intro M
  obtain ⟨a,ha⟩ := esc.eventually M
  have hn : 0 < n := by have l : 8 ≤ n := esc.high 0; omega
  obtain ⟨b,hb⟩ := reaches_unit n hn
  obtain ⟨i,hi⟩ := expanding_suffix _ (esc.tail (b+a))
  rw [← run_add] at hi
  refine ⟨_,ha (b+a+i) (by omega),?_,esc.tail _,hi,multiplier_diverges _ (esc.tail _)⟩
  rw [Nat.add_assoc,run_add]
  exact avoid_three _ _ hb

-- The period is the first positive return. This makes the inputs
-- distinct, so the correction bound applies without dependence on t.
def Loop := ∃ n t : Nat, 2 < n ∧ 485 ≤ t ∧ run n t = n ∧ Fresh n t ∧
  (∀ i, 2^16 ≤ run n i) ∧ 3^(odds n t) < 2^t ∧
  (2^t)^9 ≤ (3^(odds n t))^9 * cap ∧
  (∀ K : Nat, 900 ≤ K → (∀ i, 2^K ≤ run n i) →
    (2^t)^9 * reserve K ≤ (3^(odds n t))^9 * 101^K)

theorem primitive (n k : Nat) (hk : 0 < k) (e : run n k = n) :
    ∃ t, 0 < t ∧ run n t = n ∧ Fresh n t := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : Fresh n k
    · exact ⟨k,hk,e,h⟩
    apply Classical.byContradiction
    intro no
    apply h
    intro i j l lt eq
    have r : run n (i+(k-j)) = n := by
      rw [run_add,eq,← run_add,Nat.add_sub_of_le (Nat.le_of_lt lt),e]
    exact no (ih _ (by omega) (by omega) r)

theorem loop_of_cycle (h : ¬ NoNontrivialCycle) : Loop := by
  apply Classical.byContradiction
  intro no
  apply h
  intro n k hn hk e
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨t,ht,r,f⟩ := primitive n k hk e
  have floor (i : Nat) : 2^16 ≤ run n i := by
    apply Nat.le_of_not_gt
    intro low
    have win := descentOK_sound _ _ small_65536 _ (run_pos n i hn) low
    obtain ⟨a,ha⟩ := hits n (rewind n i win)
    exact Nat.not_lt_of_ge (cycle_trivial n k a hk e ha) big
  have high : High n := fun i => Nat.le_trans (by decide : 8 ≤ 2^16) (floor i)
  have b := uniform n t high (cycle_mod n t hn ht r) (cycle_sep n t ht r) f
  rw [r,Nat.mul_pow,Nat.mul_pow,Nat.mul_comm _ (n^9),Nat.mul_assoc] at b
  have len := Nat.le_of_not_gt (fun l => Nat.not_lt_of_ge (no_short_cycles n t hn ht l r) big)
  exact no ⟨n,t,big,len,r,f,floor,cycle_ratio n t hn ht r,
    Nat.le_of_mul_le_mul_left b (Nat.pow_pos hn),fun K hK => cycle_tail n t K hK ht r f⟩

theorem obstruction : ¬ Conjecture ↔ Runaway ∨ Loop := by
  constructor
  · intro no
    by_cases h : NoDivergence
    · exact .inr (loop_of_cycle (fun c => no (conjecture_iff_split.mpr ⟨h,c⟩)))
    · exact .inl (runaway_of_unbounded h)
  · intro bad yes
    obtain ⟨d,c⟩ := conjecture_iff_split.mp yes
    rcases bad with r | l
    · obtain ⟨n,hn,_,_,expand,_⟩ := r 1
      obtain ⟨j,hj⟩ := contracts_of_bounded d n hn
      cases j with
      | zero => simp [odds] at hj
      | succ j => exact Nat.not_lt_of_ge (Nat.le_of_lt hj) (expand _ (by omega))
    · obtain ⟨n,t,big,len,e,_⟩ := l
      exact Nat.not_lt_of_ge (c n t (by omega) (by omega) e) big

end Collatz
