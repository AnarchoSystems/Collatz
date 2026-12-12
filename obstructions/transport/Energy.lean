import obstructions.density.TopBit

/-!
A proof plan based on the mean square of the parity imbalance.
The last step is stated first, with the three required estimates explicit.
-/
namespace Collatz.Energy
open Boundaries TopBit

def sq (a b : Nat) := (a-b)^2 + (b-a)^2
def cost (t x : Nat) := sq (2*odds x t) t
def energy (k t : Nat) := total (cost t) 1 (2^k)
def late (k t : Nat) := total (fun x => cost t (run x t)) 1 (2^k)
def contrast (k t : Nat) := total
  (fun x => sq (2*odds x t) (2*odds (run x t) t)) 1 (2^k)

def Transport (C k : Nat) := ∀ j < k, let t := 2^j
  late k t ≤ energy k t + C*2^k*t

def Separation (C k : Nat) := ∀ j < k, let t := 2^j
  energy k t ≤ contrast k t + C*2^k*t

def Control := ∃ C : Nat, ∀ L, ∃ k ≥ L, Transport C k ∧ Separation C k

def Propagation := ∀ C k, Transport C k → Separation C k →
  energy k (2^k) ≤ (3*C+1)*2^k*3^k

def Detection := ¬ Conjecture → ∀ A : Nat, ∃ L, ∀ k ≥ L,
  A*2^k*3^k < energy k (2^k)

theorem finish (detect : Detection) (propagate : Propagation) (control : Control) :
    Conjecture := by
  apply Classical.byContradiction
  intro no
  obtain ⟨C,h⟩ := control
  obtain ⟨L,large⟩ := detect no (3*C+1)
  obtain ⟨k,p,a,b⟩ := h L
  exact Nat.not_lt_of_ge (propagate C k a b) (large k p)


theorem parallelogram (x t : Nat) :
    cost (t+t) x + sq (2*odds x t) (2*odds (run x t) t) =
    2*cost t x + 2*cost t (run x t) := by
  unfold cost
  rw [odds_add]
  have aux (a b : Nat) : sq a b + 2*a*b = a^2+b^2 := by
    unfold sq
    rcases Nat.le_total a b with h|h
    · have : a+(b-a)=b := by omega
      rw [Nat.sub_eq_zero_of_le h]
      grind
    · have : b+(a-b)=a := by omega
      rw [Nat.sub_eq_zero_of_le h]
      grind
  generalize odds x t = a, odds (run x t) t = b
  have := aux (2*(a+b)) (t+t)
  have := aux (2*a) (2*b)
  have := aux (2*a) t
  have := aux (2*b) t
  grind

theorem identity (k t : Nat) :
    energy k (t+t) + contrast k t = 2*energy k t + 2*late k t := by
  unfold energy contrast late
  rw [← sum_plus,← sum_scale,← sum_scale,← sum_plus]
  exact congrArg (fun f => total f 1 (2^k)) (funext fun x => parallelogram x t)

theorem start (k : Nat) : energy k 1 = 2^k := by
  have h : cost 1 = fun _ => 1 := by
    funext x
    unfold cost sq
    rw [odds,odds]
    rcases (show x%2=0 ∨ x%2=1 by omega) with e|e <;> rw [e] <;> rfl
  rw [energy,h,sum_constant,Nat.mul_one]

theorem propagation : Propagation := by
  intro C k a b
  have h (j : Nat) (p : j ≤ k) :
      energy k (2^j)+3*(C*2^k*2^j) ≤ (3*C+1)*2^k*3^j := by
    induction j with
    | zero => simp only [Nat.pow_zero,start,Nat.mul_one,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]; omega
    | succ j ih =>
      have u : late k (2^j) ≤ energy k (2^j) + C*2^k*2^j := a j p
      have v : energy k (2^j) ≤ contrast k (2^j) + C*2^k*2^j := b j p
      have w := identity k (2^j)
      specialize ih (by omega)
      rw [Nat.pow_succ 2, Nat.pow_succ 3,← Nat.mul_assoc (C*_),← Nat.mul_assoc _ (3^j),
        Nat.mul_two (2^j)]
      omega
  have := h k (Nat.le_refl k)
  omega


theorem step_price (x : Nat) (p : 3≤x) :
    2^5 * (step x)^5 ≤ 2^(9*(x%2))*x^5 := by
  rw [← Nat.mul_pow]
  by_cases h : x%2=0
  · rw [h,show 2*step x=x by unfold step; split <;> omega]
    simp
  rw [show x%2=1 by omega,Nat.mul_one]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<3^5)
  rw [← Nat.mul_pow,← Nat.mul_assoc (3^5)]
  have w := Nat.pow_le_pow_left (show 3*(2*step x) ≤ 10*x by unfold step; split <;> omega) 5
  rw [Nat.mul_pow 10] at w
  exact Nat.le_trans w (Nat.mul_le_mul_right _ (by decide))

theorem price (x t : Nat) (p : 0<x) (bad : ¬ReachesOne x) :
    2^(5*t)*(run x t)^5 ≤ 2^(9*odds x t)*x^5 := by
  induction t generalizing x with
  | zero => simp [run,odds]
  | succ t ih =>
    have u := ih (step x) (step_pos x p) (fun h => bad (.back h))
    have v := step_price x (by
      have := Nat.le_of_not_gt (fun e => bad (small x p e))
      omega)
    rw [run,odds,Nat.mul_succ,Nat.pow_add,Nat.mul_add,Nat.pow_add,Nat.mul_comm (2^(5*t)),
      Nat.mul_assoc,Nat.mul_comm (2^(9*(x%2))),Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ u)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_left_comm ..)) (Nat.mul_le_mul_left _ v))

theorem bias {x k t : Nat} (p : 0<x) (q : x ≤ 2^k) (bad : ¬ReachesOne x) : 5*t ≤ 9*odds x t + 5*k := by
  have a := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (run_pos x t p) (n:=5)))
    (Nat.le_trans (price x t p bad) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left q 5)))
  rw [← Nat.pow_mul,← Nat.pow_add] at a
  have b := Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge a (Nat.pow_lt_pow_right (by decide) h))
  omega

theorem individual {x k t : Nat} (p : 0<x) (q : x ≤ 2^k) (bad : ¬ReachesOne x)
    (long : 20*k ≤ t) : t^2 ≤ 324*cost t x := by
  have := bias (t:=t) p q bad
  have w := Nat.pow_le_pow_left (show t ≤ 18*(2*odds x t-t) by omega) 2
  rw [Nat.mul_pow] at w
  unfold cost sq
  omega


def Signal (f : Nat → Nat → Nat) := ∀ {x k t : Nat}, 0<x → x ≤ 2^k → ¬ReachesOne x →
  20*k ≤ t → t^2 ≤ 324*f t x

theorem aggregate (cost : Nat → Nat → Nat) (hit : Signal cost) {xs : List Nat} {k t : Nat} (h : Forest.exceptions (2^k) xs)
    (long : 20*k ≤ t) : xs.length*t^2 ≤ 324*total (cost t) 1 (2^k) := by
  let f (x : Nat) := if x=0 then 0 else cost t x
  have a (ys : List Nat) (sub : ys ⊆ xs) : ys.length*t^2 ≤ 324*(ys.map f).sum := by
    induction ys with
    | nil => simp
    | cons x ys ih =>
      obtain ⟨p,q,bad⟩ := h.2 x (sub (by simp))
      rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,Nat.mul_add,Nat.add_comm]
      have e : f x = cost t x := ite_eq_right (by omega)
      rw [e]
      exact Nat.add_le_add (hit p q bad long) (ih (fun _ z => sub (List.mem_cons_of_mem _ z)))
  have b := sum_total xs f (1+2^k) h.1 (fun x hx => by have := (h.2 x hx).2.1; omega)
  rw [split_total,show total f 0 1 = 0 by rfl,Nat.zero_add,Nat.zero_add] at b
  have u (x) : f x ≤ cost t x := by unfold f; split <;> omega
  exact Nat.le_trans (a xs fun _ z => z) (Nat.mul_le_mul_left _ (Nat.le_trans b (sum_mono _ _ u)))

theorem room (C A : Nat) : ∃ L, ∀ k ≥ L, ∃ s : Nat,
    C*s^4 ≤ 2^k ∧ 324*A*3^k < s^3*2^k := by
  let D := 324*A*3^(C+8)
  refine ⟨C+8*D,fun k l => ?_⟩
  let j := (k-C)/8
  have lo : C+8*j ≤ k := by unfold j; omega
  have hi : k ≤ C+8+8*j := by unfold j; omega
  refine ⟨2^(2*j),?_,?_⟩
  · have u : C ≤ 2^C := Nat.le_of_lt Nat.lt_two_pow_self
    rw [← Nat.pow_mul,show 2*j*4=8*j by omega]
    exact Nat.le_trans (Nat.mul_le_mul_right _ u) (by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) lo)
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi)) ?_
  rw [Nat.pow_add 3 (C+8),Nat.pow_mul 3 8,← Nat.mul_assoc]
  have u : D < 2^j := Nat.lt_of_le_of_lt (by unfold j; omega) Nat.lt_two_pow_self
  refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right u (Nat.pow_pos (by decide))) ?_
  rw [← Nat.mul_pow,← Nat.pow_mul,← Nat.pow_add]
  have w : (2*3^8)^j ≤ (2^14)^j := Nat.pow_le_pow_left (by decide) _
  rw [← Nat.pow_mul] at w
  exact Nat.le_trans w (Nat.pow_le_pow_right (by decide) (by omega))

theorem detect_signal (f : Nat → Nat → Nat) (hit : Signal f) :
    ¬Conjecture → ∀ A : Nat, ∃ L, ∀ k ≥ L, A*2^k*3^k < total (f (2^k)) 1 (2^k) := by
  intro no A
  obtain ⟨C,_,f⟩ := Forest.exceptions_if_false no
  obtain ⟨L,h⟩ := room C A
  refine ⟨L+10,fun k l => ?_⟩
  obtain ⟨s,a,b⟩ := h k (by omega)
  obtain ⟨xs,n,d,g⟩ := f s
  have long : 20*k ≤ 2^k := by
    have u (m : Nat) (p : 10 ≤ m) : 20*m ≤ 2^m := by
      induction p with
      | refl => decide
      | @step i w ih => have := Nat.lt_two_pow_self (n:=i); have := Nat.pow_le_pow_right (by decide : 0<2) w; rw [Nat.pow_succ]; omega
    exact u k (by omega)
  have e : Forest.exceptions (2^k) xs := by
    refine ⟨d,fun x hx => ?_⟩
    obtain ⟨p,q,r⟩ := g x hx
    exact ⟨p,Nat.le_trans q a,r⟩
  have u := Nat.lt_of_lt_of_le b (Nat.mul_le_mul_right _ n)
  have z := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right u (Nat.pow_pos (by decide : 0<2) (n:=k)))
    (by rw [Nat.mul_assoc xs.length,← Nat.pow_two]; exact aggregate _ hit e long)
  apply Nat.lt_of_mul_lt_mul_left (a:=324)
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (by ac_rfl)) z


theorem detection : Detection := detect_signal cost (fun p q b l => individual p q b l)

theorem of_control (control : Control) : Conjecture :=
  finish detection propagation control

end Collatz.Energy
