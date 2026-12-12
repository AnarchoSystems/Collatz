import obstructions.density.Compression

/-!
The low k bits before and after k shortcut steps are independent over a
complete block of 2^(2k) inputs. Apply this to a periodic outcome function.
-/
namespace Collatz.TopBit
open Boundaries Compression LogGap

def Period (f : Nat → Nat) (N : Nat) := ∀ i, f (i+N) = f i

theorem stride (f : Nat → Nat) (k a b : Nat) (p : Period f (2^k)) (o : b%2=1) :
    total (fun i => f (a+b*i)) 0 (2^k) = total f 0 (2^k) := by
  induction k generalizing f a with
  | zero =>
    have u (n : Nat) : f n = f 0 := by
      induction n with
      | zero => rfl
      | succ n ih => exact (p n).trans ih
    simp [total,u a]
  | succ k ih =>
    let N := 2^k
    change Period f (N*2) at p
    have q (x : Nat) (j : Nat) : f (x+N*2*j) = f x := by
      induction j with
      | zero => simp
      | succ j h => rw [Nat.mul_succ,← Nat.add_assoc,p _,h]
    have w (x : Nat) : f (x+b*N) = f (x+N) := by
      rw [show b*N=N+N*2*(b/2) by
        have u := congrArg (N*·) (show b=1+2*(b/2) by omega)
        rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc] at u
        exact (Nat.mul_comm b N).trans u]
      rw [← Nat.add_assoc,q]
    let g (i : Nat) := f i + f (i+N)
    have pg : Period g (2^k) := by
      intro i
      change f (i+N)+f (i+N+N)=_
      rw [Nat.add_assoc,← Nat.mul_two,p _,Nat.add_comm]
    have z (m : Nat) : total (fun i => f (a+b*i)) 0 m +
        total (fun i => f (a+b*i)) N m = total (fun i => g (a+b*i)) 0 m := by
      induction m with
      | zero => rfl
      | succ m h =>
        simp only [total,Nat.zero_add,Nat.mul_add b N,Nat.add_comm (b*N),← Nat.add_assoc a,w]
        unfold g at *
        omega
    rw [Nat.pow_succ,Nat.mul_two,split_total,split_total f,Nat.zero_add,z,ih g a pg]
    have y (m : Nat) : total g 0 m = total f 0 m + total f N m := by
      induction m with
      | zero => rfl
      | succ m h =>
        rw [total,h,total.eq_2 f 0,total.eq_2 f N,Nat.zero_add,Nat.add_comm N m]
        unfold g
        omega
    exact y _


theorem halves (f : Nat → Nat) (n : Nat) :
    total f 0 (n*2) = total (fun i => f (2*i)) 0 n + total (fun i => f (2*i+1)) 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.succ_mul,Nat.mul_comm n 2] at *
    simp only [total,Nat.zero_add]
    omega

theorem next (f : Nat → Nat) (k : Nat) (p : Period f (2^k)) :
    total (fun i => f (step i)) 0 (2^(k+1)) = 2*total f 0 (2^k) := by
  rw [Nat.pow_succ,halves]
  simp only [show ∀ i, step (2*i)=i by intro i; unfold step; split <;> omega,
    show ∀ i, step (2*i+1)=2+3*i by intro i; unfold step; split <;> omega]
  rw [stride f k 2 3 p (by decide),Nat.two_mul]

theorem iter (f : Nat → Nat) (k t : Nat) (p : Period f (2^k)) :
    total (fun i => f (run i t)) 0 (2^(k+t)) = 2^t*total f 0 (2^k) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    have u (x j : Nat) : f (x+2^k*j) = f x := by
      induction j with
      | zero => simp
      | succ j h => rw [Nat.mul_succ,← Nat.add_assoc,p _,h]
    have q : Period (fun i => f (run i t)) (2^(k+t)) := by
      intro i
      dsimp only
      rw [Nat.add_comm k,Nat.pow_add,affine,Nat.mul_comm (3^_),u]
    simp only [run]
    rw [← Nat.add_assoc,next _ _ q,ih,Nat.pow_succ 2 t]; ac_rfl

theorem columns (f : Nat → Nat) (w h : Nat) :
    total f 0 (w*h) = total (fun i => total (fun j => f (i+w*j)) 0 h) 0 w := by
  induction h with
  | zero => simp [total,sum_constant]
  | succ h ih =>
    simp only [total.eq_2,Nat.zero_add]
    rw [sum_plus,Nat.mul_succ,split_total,ih,Nat.zero_add]
    have a (m : Nat) : total (fun i => f (i+w*h)) 0 m = total f (w*h) m := by
      induction m with
      | zero => rfl
      | succ m z => rw [total,total.eq_2 f,z,Nat.zero_add,Nat.add_comm m]
    rw [a]

noncomputable def low (k x : Nat) := color (x%2^k)
noncomputable def loss (k t x : Nat) := diff (low k x) (low k (run x t))

theorem independent (k : Nat) : total (loss k k) 0 (2^(k+k)) =
    total (fun i => total (fun j => diff (low k i) (low k j)) 0 (2^k)) 0 (2^k) := by
  rw [Nat.pow_add,columns]
  apply congrArg (fun f => total f 0 (2^k))
  funext i
  simp only [loss,low,affine,Nat.add_mul_mod_self_left]
  exact stride (fun j => diff (low k i) (low k j)) k (run i k) _ (by
    intro x; simp [low,Nat.add_mod_right]) (odd_pow _)


theorem periodic (k t : Nat) : Period (loss k t) (2^(k+t)) := by
  intro i
  unfold loss low
  rw [Nat.pow_add,Nat.add_mul_mod_self_left,Nat.mul_comm (2^k),affine,
    Nat.mul_comm (3^_),Nat.add_mul_mod_self_left]

theorem twice (f : Nat → Nat) (N : Nat) (p : Period f N) :
    total f 0 (N*2) = 2*total f 0 N := by
  have a (m : Nat) : total f N m = total f 0 m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [total,total.eq_2 f 0,ih,Nat.zero_add,Nat.add_comm N,p _]
  rw [Nat.mul_two,split_total,Nat.zero_add,a,Nat.two_mul]

theorem path (k t : Nat) :
    2*total (loss k t) 0 (2^(k+t)) ≤ t*2^t*total (loss k 1) 0 (2^(k+1)) := by
  induction t with
  | zero =>
    rw [show loss k 0 = fun _ => 0 by funext x; simp [loss,run,diff],sum_constant]; simp
  | succ t ih =>
    have w (x : Nat) : loss k (t+1) x ≤ loss k t x + loss k 1 (run x t) := by
      unfold loss
      rw [run_add x t]
      exact tri ..
    have a := sum_mono 0 (2^(k+(t+1))) w
    rw [sum_plus,← Nat.add_assoc,Nat.pow_succ,twice _ _ (periodic k t),
      ← Nat.pow_succ,Nat.succ_eq_add_one,show k+t+1=k+1+t by omega,iter _ _ _ (periodic k 1)] at a
    rw [← Nat.add_assoc,show k+t+1=k+1+t by omega,Nat.succ_mul t,Nat.add_mul,
      Nat.pow_succ 2 t]
    refine Nat.le_trans (Nat.mul_le_mul_left 2 a) ?_
    rw [Nat.mul_add]
    apply Nat.add_le_add
    · exact Nat.le_trans (Nat.mul_le_mul_left 2 ih) (Nat.le_of_eq (by ac_rfl))
    · exact Nat.le_of_eq (by ac_rfl)

noncomputable def flipCost (k i : Nat) := diff (color i) (color (i+2^k))
noncomputable def flips (k : Nat) := total (flipCost k) 0 (2^k)
noncomputable def errorAt (k i : Nat) := diff (low k i) (color i)

theorem errors (k : Nat) : total (errorAt k) 0 (2^(k+1)) = flips k := by
  let N := 2^k
  have aux (m : Nat) (l : m ≤ N) :
      total (errorAt k) 0 m = 0 ∧ total (errorAt k) N m = total (flipCost k) 0 m := by
    induction m with
    | zero => exact ⟨rfl,rfl⟩
    | succ m ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      have s : m%2^k=m := Nat.mod_eq_of_lt (by change m < N; omega)
      have e : errorAt k m=0 := by simp [errorAt,low,s,diff]
      have f : errorAt k (N+m)=flipCost k m := by
        unfold errorAt low flipCost N
        rw [Nat.add_comm (2^k),Nat.add_mod_right,s]
      simp only [total,Nat.zero_add,e,f,a,b,Nat.add_zero,and_self]
  obtain ⟨a,b⟩ := aux N (Nat.le_refl _)
  rw [Nat.pow_succ,Nat.mul_two,split_total,Nat.zero_add,a,Nat.zero_add,b]
  rfl

theorem errors4 (k : Nat) : total (errorAt k) 0 (2^(k+2)) ≤ 2*flips k+flips (k+1) := by
  let N := 2^(k+1)
  have w (m : Nat) : total (errorAt k) N m ≤
      total (errorAt k) 0 m + total (flipCost (k+1)) 0 m := by
    induction m with
    | zero => exact Nat.le_refl _
    | succ m ih =>
      have u : errorAt k (N+m) ≤ errorAt k m + flipCost (k+1) m := by
        unfold errorAt low flipCost N
        rw [Nat.add_comm (2^(k+1)),Nat.pow_succ,Nat.add_mul_mod_self_left]
        exact tri ..
      simp only [total,Nat.zero_add]
      omega
  rw [Nat.pow_succ 2 (k+1),Nat.mul_two,split_total,Nat.zero_add,errors]
  specialize w N
  unfold N at w
  rw [errors] at w
  unfold flips at *
  omega

theorem skip (f : Nat → Nat) (n : Nat) : total (fun i => f (2+3*i)) 0 n ≤ total f 0 (3*n) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,Nat.mul_succ,split_total,Nat.zero_add,Nat.zero_add]
    simp only [total,Nat.add_zero,Nat.add_comm 2 (3*n)]
    omega

theorem one (k : Nat) :
    total (loss k 1) 0 (2^(k+1)) ≤ 3*flips k + flips (k+1) := by
  have a (x : Nat) : loss k 1 x ≤ errorAt k x + errorAt k (step x) := by
    unfold loss errorAt
    rw [run,run,step_color,show ∀ a b, diff a b=diff b a by
      intro a b; cases a <;> cases b <;> decide]
    rw [Nat.add_comm]
    have w := tri (low k (step x)) (color x) (low k x)
    unfold diff at *
    grind
  have w := sum_mono 0 (2^(k+1)) a
  rw [sum_plus,errors,Nat.pow_succ,halves (fun i => errorAt k (step i))] at w
  simp only [show ∀ i, step (2*i)=i by intro i; unfold step; split <;> omega,
    show ∀ i, step (2*i+1)=2+3*i by intro i; unfold step; split <;> omega] at w
  have u := skip (errorAt k) (2^k)
  have z := errors4 k
  rw [show 2^(k+2)=3*2^k+2^k by rw [Nat.pow_add]; omega,split_total] at z
  have h : total (errorAt k) 0 (2^k) = 0 := by
    suffices ∀ n ≤ 2^k, total (errorAt k) 0 n = 0 from this _ (Nat.le_refl _)
    intro n p
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [total,ih (by omega),Nat.zero_add]
      simp [errorAt,low,Nat.mod_eq_of_lt (by omega : n<2^k),diff]
  rw [Nat.pow_succ]
  change total (fun i => errorAt k i) 0 (2^k) = 0 at h
  omega


theorem rows {k m : Nat} {xs : List Nat} (h : OddHits xs (2^k) m)
    (c : Bool) (different : c ≠ color m) :
    xs.length ≤ total (fun j => diff c (low k j)) 0 (2^k) := by
  refine Nat.le_trans ?_ (sum_total xs _ _ h.1 (fun _ hx => (h.2 _ hx).2.1))
  have g : ∀ l : List Nat, l ⊆ xs → l.length ≤ (l.map (fun j => diff c (low k j))).sum := by
    intro l sub
    induction l with
    | nil => simp
    | cons x l ih =>
      have u := h.2 x (sub (by simp))
      have a : low k x=color m := by rw [low,Nat.mod_eq_of_lt u.2.1,visits_color u.2.2]
      specialize ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
      rw [List.length_cons,List.map_cons,List.sum_cons,a,show diff c (color m)=1 from ite_eq_right different]
      omega
  exact g xs (fun _ i => i)

theorem pressure {k u v : Nat} {xs ys : List Nat} (a : OddHits xs (2^k) u)
    (b : OddHits ys (2^k) v) (d : color u ≠ color v) :
    2*(xs.length*ys.length) ≤ k*2^k*(3*flips k+flips (k+1)) := by
  let f (i : Nat) := total (fun j => diff (low k i) (low k j)) 0 (2^k)
  have w (l : List Nat) (sub : l ⊆ xs) : l.length*ys.length ≤ (l.map f).sum := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have h := a.2 x (sub (by simp))
      have e : low k x=color u := by rw [low,Nat.mod_eq_of_lt h.2.1,visits_color h.2.2]
      rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,Nat.add_comm]
      exact Nat.add_le_add (rows b _ (e ▸ d)) (ih (fun _ hx => sub (List.mem_cons_of_mem _ hx)))
  have g := Nat.le_trans (w xs fun _ h => h) (sum_total xs f _ a.1 (fun _ h => (a.2 _ h).2.1))
  have z := path k k
  rw [independent] at z
  exact Nat.le_trans (Nat.mul_le_mul_left 2 g)
    (Nat.le_trans z (Nat.mul_le_mul_left _ (one k)))

theorem forced (density : DensityInput) (no : ¬ Conjecture) :
    ∃ C K : Nat, ∀ k ≥ K, 2^k ≤ C*k*(3*flips k+flips (k+1)) := by
  obtain ⟨j,_,bad⟩ := (Progressions.mixed no 1 3 0 (by decide)).2
  obtain ⟨A,u⟩ := density 1 (by decide)
  obtain ⟨B,v⟩ := density (1+3*j) (by omega)
  refine ⟨A*B,A+B,fun k l => ?_⟩
  have large : k<2^k := Nat.lt_two_pow_self
  obtain ⟨xs,a,b⟩ := u (2^k) (by omega)
  obtain ⟨ys,c,d⟩ := v (2^k) (by omega)
  have z := pressure a c (by simp [color,show ReachesOne 1 from .one,bad])
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^k by omega)
  refine Nat.le_trans (Nat.mul_le_mul b d) ?_
  rw [Nat.mul_mul_mul_comm A]
  have w := Nat.mul_le_mul_left (A*B) (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0<2)) z)
  exact Nat.le_trans w (Nat.le_of_eq (by ac_rfl))


/-- Compare the two endpoints after their common initial parity sequence. -/
def meet (k T x : Nat) :=
  joins (run x k) (run x k + 3^odds x k) T

def miss (k T x : Nat) := if meet k T x then 0 else 1
def misses (k T : Nat) := total (miss k T) 0 (2^k)

theorem charge (k T : Nat) : flips k ≤ misses k T := by
  apply sum_mono
  intro x
  unfold miss
  split
  · rename_i h
    have e := affine x 1 k
    simp only [Nat.mul_one] at e
    unfold meet at h
    have g := join_color h
    rw [← e,invariant,invariant] at g
    simp [flipCost,diff,g]
  · unfold flipCost diff
    split <;> decide

def Test := ∀ C K : Nat, ∃ k ≥ K, ∃ T : Nat,
  C*k*(3*misses k T + misses (k+1) T) < 2^k

theorem eventual (yes : Conjecture) (k : Nat) :
    ∃ B, ∀ T ≥ B, ∀ x, 0<x → x<2^k → meet k T x = true := by
  obtain ⟨B,h⟩ := Forest.clears yes (2^(k+1)+1)
  refine ⟨B,fun T l x p q => ?_⟩
  have m : x+2^k < 2^(k+1)+1 := by rw [Nat.pow_succ]; omega
  obtain ⟨i,u,e⟩ := Routes.within_run _ _ (h T l x p (by omega))
  obtain ⟨j,v,f⟩ := Routes.within_run _ _ (h T l (x+2^k) (by omega) (by omega))
  have a (y s : Nat) (w : run y s=1) (r : s≤T) :
      ∃ b ≤ T, run (run y k) b = run 1 k := by
    exact ⟨s,r,by rw [← run_add,Nat.add_comm,run_add,w]⟩
  obtain ⟨i,u,e⟩ := a _ _ e u
  obtain ⟨j,v,f⟩ := a _ _ f v
  have z := affine x 1 k
  simp only [Nat.mul_one] at z
  unfold meet
  rw [← z]
  simp only [joins,List.any_eq_true,List.mem_range,beq_iff_eq]
  exact ⟨i,by omega,j,by omega,e.trans f.symm⟩

theorem clear (yes : Conjecture) (k : Nat) :
    ∃ B, ∀ T ≥ B, misses k T ≤ 1 := by
  obtain ⟨B,h⟩ := eventual yes k
  refine ⟨B,fun T l => ?_⟩
  have g (x : Nat) (p : 0<x) (q : x<2^k) : miss k T x=0 := by
    simp [miss,h T l x p q]
  suffices ∀ m ≤ 2^k, total (miss k T) 0 m ≤ 1 from this _ (Nat.le_refl _)
  intro m r
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rw [total,Nat.zero_add]
    by_cases hm : m=0
    · subst m; unfold miss; simp [total]; split <;> decide
    rw [g m (by omega) (by omega),Nat.add_zero]
    exact ih (by omega)

theorem top_iff (density : DensityInput) : Conjecture ↔ Test := by
  constructor
  · intro yes C K
    let k := 5+K+4*C
    obtain ⟨a,u⟩ := clear yes k
    obtain ⟨b,v⟩ := clear yes (k+1)
    refine ⟨k,by unfold k; omega,a+b,?_⟩
    have g := u (a+b) (by omega)
    have h := v (a+b) (by omega)
    refine Nat.lt_of_lt_of_le ?_ (LogGap.square k (by unfold k; omega))
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (C*k) (show 3*misses k (a+b)+misses (k+1) (a+b) ≤ 4 by omega)) ?_
    rw [Nat.mul_right_comm,Nat.pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by unfold k; omega) (by unfold k; omega)
  · intro test
    apply Classical.byContradiction
    intro no
    obtain ⟨C,K,f⟩ := forced density no
    obtain ⟨k,l,T,h⟩ := test C K
    exact Nat.not_lt_of_ge (Nat.le_trans (f k l) (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_left _ (charge k T)) (charge (k+1) T)))) h

end Collatz.TopBit
