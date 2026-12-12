import obstructions.density.LogGap
import obstructions.neighbors.Horizon

/-!
Count repeated pairs of endpoints after exposing a full binary block.
We track the additive error as well as the linear multiplier.
-/
namespace Collatz.Compression
open Boundaries Horizon

def errAt (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if run x k % 2 = 0 then errAt x k + 2^k else 3*errAt x k

theorem exact_run (x k : Nat) :
    2^k*(run x k+1) = 3^(odds x k)*(x+1)+errAt x k := by
  induction k with
  | zero => simp [run,odds,errAt]
  | succ k ih =>
    rw [run_add x k,odds_add x k,run,run,odds,odds,Nat.add_zero,
      Nat.pow_succ 2, Nat.mul_assoc,Nat.pow_add,errAt]
    split
    · rename_i h
      rw [h,Nat.pow_zero,Nat.mul_one,
        show 2*(step (run x k)+1) = (run x k+1)+1 by unfold step; split <;> omega,
        Nat.mul_add,Nat.mul_one,ih,Nat.add_assoc]
    · rename_i h
      rw [show run x k%2 = 1 by omega,Nat.pow_one,
        show 2*(step (run x k)+1) = 3*(run x k+1) by unfold step; split <;> omega,
        Nat.mul_left_comm,ih,Nat.mul_right_comm (3^(odds x k))]
      omega

theorem err_pair (x k : Nat) :
    errAt x (k+1)+errAt (x+2^k) (k+1) = 4*errAt x k+2^k := by
  have a := affine x 1 k
  have b := shift_odds x k 1
  simp only [Nat.mul_one] at a b
  have w := exact_run (x+2^k) k
  rw [b,a,Nat.add_right_comm x,Nat.add_right_comm (run x k),Nat.mul_add,Nat.mul_add _ (x+1),
    Nat.mul_comm (3^_) (2^k),exact_run] at w
  have p := odd_pow (odds x k)
  rw [errAt,errAt,a]
  split <;> split <;> omega

theorem err_sum (a k : Nat) :
    4*total (fun x => errAt x k) a (2^k) = k*4^k := by
  induction k with
  | zero => simp [total,errAt]
  | succ k ih =>
    have pairs (n : Nat) :
        total (fun x => errAt x (k+1)) a n +
        total (fun x => errAt x (k+1)) (a+2^k) n =
        4*total (fun x => errAt x k) a n+n*2^k := by
      induction n with
      | zero => simp [total]
      | succ n w =>
        have u := err_pair (a+n) k
        rw [Nat.add_right_comm a] at u
        simp only [total,Nat.succ_mul]
        omega
    rw [Nat.pow_succ 2 k,Nat.mul_two,split_total,pairs,ih,← Nat.mul_pow,
      Nat.pow_succ 4 k,Nat.succ_mul k]
    change 4*(k*4^k+4^k) = _
    rw [Nat.mul_add,Nat.mul_comm 4 (k*_),Nat.mul_assoc,Nat.mul_comm 4 (4^k)]

theorem slope (x k : Nat) : 28^(2*k)*3^(odds x k) ≤ 2^k*(weight x k)^2 := by
  induction k generalizing x with
  | zero => simp [weight,odds]
  | succ k ih =>
    have p : 28^2*3^(x%2) ≤ 2*(factor x)^2 := by
      unfold factor
      split
      · rename_i h; rw [h]; decide
      · rw [show x%2=1 by omega]; decide
    rw [weight,odds,Nat.mul_succ,Nat.pow_add,Nat.pow_add,Nat.pow_succ 2,Nat.mul_pow]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ = (28^2*3^(x%2))*(28^(2*k)*3^(odds (step x) k))))
      (Nat.le_trans (Nat.mul_le_mul p (ih (step x))) (Nat.le_of_eq (by ac_rfl)))

def Regular (k R x : Nat) :=
  weight x k * R^3 ≤ 28^k ∧ errAt x k ≤ 2^k * R

theorem shrink {x k R : Nat} (h : Regular k R x) :
    3^(odds x k)*R^6 ≤ 2^k := by
  apply Nat.le_of_mul_le_mul_left _ (by exact Nat.pow_pos (by decide : 0 < 28) (n := 2*k))
  rw [← Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_right _ (slope x k)) ?_
  rw [Nat.mul_assoc,show R^6 = (R^3)^2 by rw [← Nat.pow_mul],← Nat.mul_pow,
    Nat.mul_comm 2 k,Nat.pow_mul]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.1 2)) (Nat.le_of_eq (Nat.mul_comm ..))

theorem budget (k : Nat) : (2^(k/256))^4*55^k ≤ 56^k := by
  generalize h : k/256 = q
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 256*q ≤ k by omega)
  rw [Nat.pow_add,Nat.pow_add,Nat.pow_mul 55,Nat.pow_mul 56,← Nat.mul_assoc,
    ← Nat.pow_mul,Nat.mul_comm q 4,Nat.pow_mul,← Nat.mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)


open Classical in
noncomputable def bad (k R x : Nat) := if Regular k R x then 0 else 1

theorem bad_sum (k a : Nat) (R := 2^(k/256)) (hr : R = 2^(k/256) := by rfl) :
    R*total (bad k R) a (2^k) ≤ (k+1)*2^k := by
  let N := 2^k
  let H := 28^k
  have p (x : Nat) : N*H*R*bad k R x ≤ N*R^4*weight x k + H*errAt x k := by
    unfold bad
    split
    · simp
    rename_i h
    rw [Nat.mul_one]
    by_cases w : weight x k*R^3 ≤ H
    · have u : N*R ≤ errAt x k := Nat.le_of_not_ge (fun e => h ⟨w,e⟩)
      rw [Nat.mul_right_comm,Nat.mul_comm (N*R)]
      exact Nat.le_add_left_of_le (Nat.mul_le_mul_left H u)
    · apply Nat.le_add_right_of_le
      have u := Nat.mul_le_mul_left (N*R) (Nat.le_of_not_ge w)
      rw [Nat.mul_right_comm N H,Nat.pow_succ R 3]
      exact Nat.le_trans u (Nat.le_of_eq (by ac_rfl))
  have b := sum_mono a N p
  rw [sum_scale,sum_plus,sum_scale,sum_scale,mass] at b
  have m : R^4*55^k ≤ N*H := by rw [hr]; unfold N H; rw [← Nat.mul_pow]; exact budget k
  have s : total (fun x => errAt x k) a N ≤ k*(N*N) := by
    unfold N
    rw [← Nat.mul_pow]
    have := err_sum a k
    change _ ≤ k*4^k
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (show 0<N from Nat.pow_pos (by decide)) (show 0<H from Nat.pow_pos (by decide)))
  rw [← Nat.mul_assoc]
  refine Nat.le_trans b ?_
  rw [Nat.mul_assoc N (R^4)]
  refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left N m) (Nat.mul_le_mul_left H s)) ?_
  rw [Nat.succ_mul k,Nat.mul_add]
  exact Nat.le_of_eq (by unfold N H; ac_rfl)


theorem near {k R x y : Nat} (rx : Regular k R x) (ry : Regular k R y)
    (p : 0 < R) (d : y ≤ x+R^6) (e : odds x k = odds y k) :
    run y k < run x k + 3*R := by
  have b : run y k+1 ≤ run x k+1+(1+R) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<2^k from Nat.pow_pos (by decide))
    rw [Nat.mul_add _ (run x k+1),exact_run,exact_run,← e,Nat.mul_add _ 1,Nat.mul_one]
    have w := Nat.mul_le_mul_left (3^odds x k) (show y+1 ≤ x+1+R^6 by omega)
    rw [Nat.mul_add _ (x+1)] at w
    have := shrink rx
    have := ry.2
    omega
  omega

theorem recover {k R x y : Nat} (rx : Regular k R x) (ry : Regular k R y)
    (p : 0 < R) (d : y ≤ x+R^6) (d' : x ≤ y+R^6) (e : odds x k = odds y k)
    (m : run x k % (3*R) = run y k % (3*R)) : run x k = run y k := by
  have a := near rx ry p d e
  have b := near ry rx p d' e.symm
  have u := Nat.div_add_mod (run x k) (3*R)
  have v := Nat.div_add_mod (run y k) (3*R)
  rcases Nat.lt_trichotomy (run x k/(3*R)) (run y k/(3*R)) with l|l|l
  · have := Nat.mul_le_mul_left (3*R) (Nat.succ_le_of_lt l)
    rw [Nat.mul_succ] at this
    omega
  · rw [l] at u; omega
  · have := Nat.mul_le_mul_left (3*R) (Nat.succ_le_of_lt l)
    rw [Nat.mul_succ] at this
    omega

def Same (xs : List Nat) (f : Nat → Nat) := ∀ x ∈ xs, ∀ y ∈ xs, f x = f y

theorem bins (f : Nat → Nat) (L C : Nat) (xs : List Nat) (nd : xs.Nodup)
    (small : ∀ x ∈ xs, f x < L)
    (fiber : ∀ ys : List Nat, ys ⊆ xs → ys.Nodup → Same ys f → ys.length ≤ C) :
    xs.length ≤ L*C := by
  induction L generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xs => have := small x (by simp); omega
  | succ L ih =>
    let p (x : Nat) := decide (f x = L)
    let q (x : Nat) := !p x
    have s : xs.filter p ⊆ xs := fun _ h => (List.mem_filter.mp h).1
    have t : xs.filter q ⊆ xs := fun _ h => (List.mem_filter.mp h).1
    have h := fiber _ s (nd.sublist (List.filter_sublist ..)) (by
      intro x hx y hy
      simp [p] at hx hy
      exact hx.2.trans hy.2.symm)
    have g := ih _ (nd.sublist (List.filter_sublist (p := q))) (by
      intro x hx
      have := small x (t hx)
      simp [q,p] at hx
      omega) (fun ys sub => fiber ys (List.Subset.trans sub t))
    have z (l : List Nat) : (l.filter p).length + (l.filter q).length = l.length := by
      induction l with
      | nil => rfl
      | cons x l w => cases e : p x <;> simp [q,e] <;> unfold q at w <;> omega
    rw [Nat.succ_mul]
    have := z xs
    omega


def Eligible (f : Nat → Nat) (k R x : Nat) :=
  0 < x ∧ Regular k R x ∧ Regular k R (x+1) ∧ f x = 1

open Classical in
noncomputable def selected (f : Nat → Nat) (k R n : Nat) :=
  (List.range n).filter (fun x => decide (Eligible f k R x))

theorem mem {f : Nat → Nat} {k R n x : Nat} : x ∈ selected f k R n ↔ x < n ∧ Eligible f k R x := by
  simp [selected]

theorem cover (f : Nat → Nat) (unit : ∀ x, f x ≤ 1) (k R n : Nat) :
    total f 0 n + (if n=0 then 1 else 0) ≤
    1+total (bad k R) 0 n + total (bad k R) 1 n + (selected f k R n).length := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    classical
    have e : f n ≤ (if n=0 then 1 else 0) + bad k R n + bad k R (n+1) +
        (if Eligible f k R n then 1 else 0) := by
      have := unit n
      unfold bad Eligible
      split <;> split <;> split <;> split <;> first | omega | grind
    simp only [total,Nat.zero_add,Nat.add_comm 1 n,selected,List.range_succ,
      List.filter_append,List.length_append] at ih ⊢
    by_cases h : Eligible f k R n <;> simp [h] at e ⊢ <;> omega

/-- All starts share one block, both odd counts and both endpoints. -/
def Repeated (f : Nat → Nat) (k R : Nat) (xs : List Nat) :=
  xs.Nodup ∧ R^3 < xs.length ∧ (∀ x ∈ xs, x < 2^k ∧ Eligible f k R x) ∧
  Same xs (fun x => x/R^6) ∧ Same xs (fun x => odds x k) ∧
  Same xs (fun x => odds (x+1) k) ∧ Same xs (fun x => run x k) ∧
  Same xs (fun x => run (x+1) k)

theorem count {f : Nat → Nat} {k R V : Nat} (p : 0 < R) (size : 2^k = V*R^6)
    (none : ¬∃ xs, Repeated f k R xs) :
    (selected f k R (2^k)).length ≤ V*((k+1)*((k+1)*(3*R*(3*R*R^3)))) := by
  apply bins (fun x => x/R^6) V _ _ ((List.nodup_range).sublist (List.filter_sublist ..))
  · intro x hx
    exact (Nat.div_lt_iff_lt_mul (Nat.pow_pos p)).mpr (size ▸ (mem.mp hx).1)
  intro a sa da ha
  apply bins (fun x => odds x k) _ _ _ da (fun x _ => Nat.lt_succ_of_le (odds_le ..))
  intro b sb db hb
  apply bins (fun x => odds (x+1) k) _ _ _ db (fun x _ => Nat.lt_succ_of_le (odds_le ..))
  intro c sc dc hc
  apply bins (fun x => run x k % (3*R)) _ _ _ dc (fun x _ => Nat.mod_lt _ (by omega))
  intro d sd dd hd
  apply bins (fun x => run (x+1) k % (3*R)) _ _ _ dd (fun x _ => Nat.mod_lt _ (by omega))
  intro l sl dl hl
  apply Nat.le_of_not_gt
  intro long
  have good (x) (hx : x ∈ l) := mem.mp (sa (sb (sc (sd (sl hx)))))
  have block : Same l (fun x => x/R^6) :=
    fun x hx y hy => ha x (sb (sc (sd (sl hx)))) y (sb (sc (sd (sl hy))))
  have left : Same l (fun x => odds x k) :=
    fun x hx y hy => hb x (sc (sd (sl hx))) y (sc (sd (sl hy)))
  have right : Same l (fun x => odds (x+1) k) :=
    fun x hx y hy => hc x (sd (sl hx)) y (sd (sl hy))
  have dist (x) (hx : x ∈ l) (y) (hy : y ∈ l) : y ≤ x+R^6 := by
    have h := Nat.lt_mul_div_succ y (Nat.pow_pos p (n := 6))
    rw [show y/R^6 = x/R^6 from block y hy x hx,Nat.mul_succ] at h
    have := Nat.mul_div_le x (R^6)
    omega
  apply none
  refine ⟨l,dl,long,good,block,left,right,?_,?_⟩
  · intro x hx y hy
    exact recover (good x hx).2.2.1 (good y hy).2.2.1 p (dist x hx y hy) (dist y hy x hx)
      (left x hx y hy) (hd x (sl hx) y (sl hy))
  · intro x hx y hy
    have := dist x hx y hy
    have := dist y hy x hx
    exact recover (good x hx).2.2.2.1 (good y hy).2.2.2.1 p (by omega) (by omega)
      (right x hx y hy) (hl x hx y hy)


theorem scale (k : Nat) : (k+1)^4 ≤ 1024^4*2^(k/256) := by
  let j := k/1024
  have a : k+1 ≤ 1024*2^j := by
    have := Nat.lt_two_pow_self (n := j)
    unfold j at *
    omega
  have b := Nat.pow_le_pow_left a 4
  rw [Nat.mul_pow,← Nat.pow_mul] at b
  exact Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (show j*4 ≤ k/256 by unfold j; omega)))

theorem rare (f : Nat → Nat) (unit : ∀ x, f x ≤ 1) (k : Nat) (none : ¬∃ xs, Repeated f k (2^(k/256)) xs) :
    2^(k/256)*total f 0 (2^k) ≤ 12*((k+1)^2*2^k) := by
  let R := 2^(k/256)
  let N := 2^k
  let V := 2^(k-k/256*6)
  have size : 2^k = V*R^6 := by
    unfold V R
    rw [← Nat.pow_mul,← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have p : 0<R := Nat.pow_pos (by decide)
  have c := Nat.mul_le_mul_left R (count p size none)
  have h : R*(selected f k R N).length ≤ 9*((k+1)^2*N) := by
    refine Nat.le_trans c ?_
    unfold N
    rw [size]
    rw [show (9:Nat) = 3*3 by decide]
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    exact Nat.le_of_eq (by ac_rfl)
  have a := Nat.mul_le_mul_left R (cover f unit k R N)
  simp only [Nat.mul_add,Nat.mul_one] at a
  have t := bad_sum k 0
  have u := bad_sum k 1
  have r : R ≤ N := Nat.pow_le_pow_right (by decide) (by omega)
  have b : (k+1)*N ≤ (k+1)^2*N := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  have d : N ≤ (k+1)*N := by rw [Nat.succ_mul]; omega
  change R*total (bad k R) 0 N ≤ (k+1)*N at t
  change R*total (bad k R) 1 N ≤ (k+1)*N at u
  change R*total f 0 N ≤ 12*((k+1)^2*N)
  omega

theorem sparse_count (f : Nat → Nat) (unit : ∀ x, f x ≤ 1) (k : Nat) (none : ¬∃ xs, Repeated f k (2^(k/256)) xs) :
    k^2*total f 0 (2^k) ≤ 12*1024^4*2^k := by
  let R := 2^(k/256)
  let N := 2^k
  have p : 0<R := Nat.pow_pos (by decide)
  have m : R*total f 0 N ≤ 12*((k+1)^2*N) :=
    rare f unit k none
  apply Nat.le_of_mul_le_mul_left _ p
  rw [Nat.mul_left_comm R]
  refine Nat.le_trans (Nat.mul_le_mul_left _ m) ?_
  have z := Nat.mul_le_mul_right (12*N) (Nat.le_trans
    (show k^2*(k+1)^2 ≤ (k+1)^4 by
      rw [show (k+1)^4 = (k+1)^2*(k+1)^2 from Nat.pow_add (k+1) 2 2]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)) (scale k))
  unfold N R at *
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at z ⊢
  exact z


theorem sparse (k : Nat) (none : ¬∃ xs, Repeated edge k (2^(k/256)) xs) :
    k^2*changes (2^k) ≤ 12*1024^4*2^k :=
  sparse_count edge (by intro x; unfold edge diff; split <;> decide) k none

theorem force_many (C : Nat) (density : LogGap.DensityInput) (no : ¬ Conjecture) (B : Nat) :
    ∃ k ≥ B, C*2^k < k^2*changes (2^k) := by
  apply Classical.byContradiction
  intro absent
  apply no
  apply LogGap.of_dyadic density
  refine ⟨C+B^2,fun k _ => ?_⟩
  rw [Nat.add_mul]
  by_cases h : B ≤ k
  · exact Nat.le_add_right_of_le (Nat.le_of_not_gt (fun e => absent ⟨k,h,e⟩))
  · have u (n : Nat) : changes n ≤ n := by
      unfold changes
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih =>
        rw [total]
        have e : edge (0+n) ≤ 1 := by unfold edge diff; split <;> decide
        omega
    exact Nat.le_add_left_of_le (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (u _))

theorem forced (density : LogGap.DensityInput) (no : ¬ Conjecture) (B : Nat) :
    ∃ k ≥ B, ∃ xs, Repeated edge k (2^(k/256)) xs := by
  obtain ⟨k,h,w⟩ := force_many (12*1024^4) density no B
  exact ⟨k,h,Classical.byContradiction fun e => Nat.not_lt_of_ge (sparse k e) w⟩

/-- This condition on a list can be checked without knowing any outcomes. -/
def Packet (k R : Nat) (xs : List Nat) :=
  xs.Nodup ∧ R^3 < xs.length ∧
  (∀ x ∈ xs, 0 < x ∧ x < 2^k ∧ Regular k R x ∧ Regular k R (x+1)) ∧
  Same xs (fun x => x/R^6) ∧ Same xs (fun x => odds x k) ∧
  Same xs (fun x => odds (x+1) k) ∧ Same xs (fun x => run x k) ∧
  Same xs (fun x => run (x+1) k)

def Test := ∃ B : Nat, ∀ k ≥ B, ∀ xs, Packet k (2^(k/256)) xs →
  ∃ x ∈ xs, ∃ T, joins (run x k) (run (x+1) k) T = true

theorem invariant (x k : Nat) : color (run x k) = color x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [run,ih,step_color]

theorem packet_iff (density : LogGap.DensityInput) : Conjecture ↔ Test := by
  constructor
  · intro yes
    refine ⟨0,fun k _ xs h => ?_⟩
    obtain ⟨x,hx⟩ := List.exists_mem_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) h.2.1)
    have p := (h.2.2.1 x hx).1
    let a := run x k
    let b := run (x+1) k
    obtain ⟨T,f⟩ := Forest.clears yes (a+b+1)
    have u : 0<a := run_pos x k p
    have v : 0<b := run_pos (x+1) k (by omega)
    obtain ⟨i,li,e⟩ := Routes.within_run _ _ (f T (Nat.le_refl _) a u (by omega))
    obtain ⟨j,lj,g⟩ := Routes.within_run _ _ (f T (Nat.le_refl _) b v (by omega))
    refine ⟨x,hx,T,?_⟩
    simp only [joins,List.any_eq_true,List.mem_range,beq_iff_eq]
    exact ⟨i,by omega,j,by omega,e.trans g.symm⟩
  · rintro ⟨B,h⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨k,l,xs,d,n,g,s⟩ := forced density no B
    have w : Packet k (2^(k/256)) xs := by
      refine ⟨d,n,?_,s⟩
      intro x hx
      obtain ⟨hi,lo,a,b,_⟩ := g x hx
      exact ⟨lo,hi,a,b⟩
    obtain ⟨x,hx,T,m⟩ := h k l xs w
    have z := join_color m
    rw [invariant,invariant] at z
    have one := (g x hx).2.2.2.2
    simp [edge,diff,z] at one

end Collatz.Compression
