import Collatz.Mirror
import obstructions.density.TopBit

/-!
Index the odd starts by i, beginning the clock immediately after the
first step. The two signs then have targets 3i+2 and 3i+1 respectively.
A certificate for level k keeps both the current and next levels.
-/
namespace Collatz.Distribution
open Boundaries

inductive Sign where
  | plus | minus
  deriving DecidableEq, Repr
open Sign

def offset : Sign → Nat
  | plus => 2
  | minus => 1

def next (s : Sign) := match s with
  | plus => step
  | minus => Mirror.step

def live (s : Sign) (x : Nat) : Nat → Nat
  | 0 => if x=1 then 0 else 1
  | t+1 => if x=1 then 0 else live s (next s x) t

def row (s : Sign) (t i : Nat) := live s (3*i+offset s) t
def count (s : Sign) (n t : Nat) := total (row s t) 0 n
def budget (k : Nat) := 2^(k/2)

theorem monotone (s : Sign) (x t : Nat) : live s x (t+1) ≤ live s x t := by
  induction t generalizing x with
  | zero =>
    show (if x=1 then 0 else (if next s x=1 then 0 else 1)) ≤ (if x=1 then 0 else 1)
    split
    · exact Nat.le_refl _
    · split <;> decide
  | succ t ih =>
    show (if x=1 then 0 else live s (next s x) (t+1)) ≤ (if x=1 then 0 else live s (next s x) t)
    split
    · exact Nat.le_refl _
    · exact ih _

theorem later (s : Sign) (n a b : Nat) (l : a≤b) : count s n b ≤ count s n a := by
  induction l with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans (sum_mono _ _ (fun i => monotone s (3*i+offset s) _)) ih


def clock (k : Nat) := 32*(k+1)

def fresh (s : Sign) (n t : Nat) :=
  total (fun i => if i%4=offset s then 0 else row s t i) 0 (4*n)

def Allowance (s : Sign) (k : Nat) :=
  fresh s (2^k) (clock (k+2)) ≤ budget k

theorem mirror_cycle (t : Nat) :
    live minus 5 t = 1 ∧ live minus 7 t = 1 ∧ live minus 10 t = 1 := by
  induction t with
  | zero => decide
  | succ t ih => exact ⟨ih.2.1,ih.2.2,ih.1⟩

theorem mirror_fails : ¬ Allowance minus 1 := by
  have a : row minus (clock 3) 2=1 := (mirror_cycle _).2.1
  have b : row minus (clock 3) 3=1 := (mirror_cycle _).2.2
  have g (t : Nat) : row minus (t+4) 4=1 := (mirror_cycle t).2.1
  have c : row minus (clock 3) 4=1 := g 124
  have h : 3 ≤ fresh minus 2 (clock 3) := by
    unfold fresh
    simp only [total,Nat.zero_add,offset]
    simp only [show 2%4≠1 by decide,show 3%4≠1 by decide,show 4%4≠1 by decide,ite_false]
    omega
  change ¬ fresh minus 2 (clock 3) ≤ 1
  omega


theorem copy (s : Sign) (i t : Nat) :
    row s (t+2) (4*i+offset s) = row s t i := by
  have g (a : Nat) (p : 0<a) : live s (4*a) (t+2) = live s a t := by
    have e (x : Nat) : next s (2*x)=x := by cases s <;> simp only [next,step,Mirror.step] <;> split <;> omega
    rw [show 4*a=2*(2*a) by omega,live,ite_eq_right (by omega),e,live,ite_eq_right (by omega),e]
  unfold row
  rw [show 3*(4*i+offset s)+offset s=4*(3*i+offset s) by omega,g _ (by cases s <;> simp [offset])]

theorem split_count (s : Sign) (n t : Nat) :
    count s (4*n) (t+2) = count s n t + fresh s n (t+2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold count fresh at *
    rw [Nat.mul_succ]
    simp only [total,Nat.zero_add]
    have w := copy s n t
    cases s <;> simp only [offset] at w ih ⊢ <;>
      simp only [show (4*n)%4=0 by omega,show (4*n+1)%4=1 by omega,
        show (4*n+2)%4=2 by omega,show (4*n+3)%4=3 by omega] <;> simp <;> omega

structure Certificate (s : Sign) (k : Nat) : Prop where
  here : count s (2^k) (clock k) ≤ budget k
  there : count s (2^(k+1)) (clock (k+1)) ≤ budget (k+1)

theorem base (s : Sign) : Certificate s 0 := by
  constructor
  · exact Nat.le_trans (later _ _ 1 _ (by decide)) (by cases s <;> decide)
  · exact Nat.le_trans (later _ _ 4 _ (by decide)) (by cases s <;> decide)

theorem double {s : Sign} {k : Nat} (old : Certificate s k) (a : Allowance s k) :
    Certificate s (k+1) := by
  refine ⟨old.there,?_⟩
  let t := clock (k+2)-2
  have e : clock (k+2)=t+2 := by unfold t clock; omega
  have h := Nat.le_trans (later s (2^k) (clock k) t (by unfold t clock; omega)) old.here
  unfold Allowance at a
  change count s (2^(k+2)) (clock (k+2)) ≤ budget (k+2)
  rw [e,Nat.pow_add,Nat.mul_comm,split_count]
  rw [e] at a
  have b : budget (k+2)=2*budget k := by
    unfold budget
    rw [show (k+2)/2=k/2+1 by omega,Nat.pow_succ']
  omega


def Estimate (s : Sign) := ∀ k, Allowance s k

theorem build {s : Sign} (h : Estimate s) (k : Nat) : Certificate s k := by
  induction k with
  | zero => exact base s
  | succ k ih => exact double ih (h _)

theorem mirror_rejects : ¬Estimate minus := fun h => mirror_fails (h 1)

open Forest

def Timed (x T : Nat) := ∃ i ≤ T, run x i = 1

theorem live_one (x T : Nat) (h : ¬Timed x T) : live plus x T = 1 := by
  have p : x≠1 := fun e => h ⟨0,Nat.zero_le _,e⟩
  induction T generalizing x with
  | zero => simp [live,p]
  | succ t ih =>
    rw [live,ite_eq_right p]
    have w : ¬Timed (step x) t := by
      rintro ⟨i,l,e⟩
      exact h ⟨i+1,by omega,e⟩
    exact ih _ w (fun e => w ⟨0,Nat.zero_le _,e⟩)

theorem slow_back {x y T : Nat} (p : 2<x) (bad : ¬Timed x T) (a : Anc y x) :
    ¬Timed y T := by
  obtain ⟨j,e⟩ := a
  rintro ⟨i,l,f⟩
  rcases Nat.le_total j i with u|u
  · exact bad ⟨i-j,by omega,by rw [← e,←run_add,Nat.add_sub_of_le u,f]⟩
  · rw [← Nat.add_sub_of_le u,run_add,f] at e
    have := (run_one (j-i)).1
    omega

def cover (t : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => if row plus t n = 1 then (3*n+2) :: ((3*n+2)/2) :: cover t n else cover t n

theorem size (t n : Nat) : (cover t n).length ≤ 2*count plus n t := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    unfold count at *
    rw [cover,total,Nat.zero_add]
    split
    · simp only [List.length_cons]; omega
    · omega

theorem mem {i n t : Nat} (l : i<n) (e : row plus t i=1) :
    3*i+2 ∈ cover t n ∧ (3*i+2)/2 ∈ cover t n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i=n
    · subst n; simp [cover,e]
    obtain ⟨a,b⟩ := ih (by omega)
    rw [cover]
    split <;> simp only [List.mem_cons,a,b,or_true,and_self]

theorem capacity {T x B N : Nat} {xs : List Nat} (p : 2<x) (bad : ¬Timed x T)
    (a : Nodes xs x B) (l : B≤N) : xs.length ≤ 2*count plus N T := by
  refine Nat.le_trans (a.1.length_le_of_subset ?_) (size T N)
  intro y hy
  obtain ⟨u,v,w⟩ := a.2 y hy
  have z := slow_back p bad w
  by_cases g : y%3=2
  · have eq : 3*(y/3)+2=y := by omega
    have f : row plus T (y/3)=1 := by rw [row,show offset plus=2 by rfl,eq]; exact live_one _ _ z
    exact eq ▸ (mem (by omega : y/3<N) f).1
  · have eq : 3*(2*y/3)+2=2*y := by omega
    have r : Anc (2*y) y := ⟨1,by rw [run,run]; unfold step; split <;> omega⟩
    have f : row plus T (2*y/3)=1 := by
      rw [row,show offset plus=2 by rfl,eq]
      exact live_one _ _ (slow_back p bad (r.trans w))
    have m := (mem (by omega : 2*y/3<N) f).2
    rwa [eq,Nat.mul_div_cancel_left _ (by decide)] at m


/-- A single finite count controls all unit targets, even on cycles. -/
theorem fast_of_count {x s N T : Nat} (u : x%3 ≠ 0) (pos : 0<T)
    (l : 2^41*x*s^4 ≤ N) (r : 2*count plus N T < s^3) :
    Timed x T := by
  by_cases p : 2<x
  case neg =>
    rcases (show x=1 ∨ x=2 by omega) with rfl|rfl
    · exact ⟨0,by omega,rfl⟩
    · exact ⟨1,by omega,rfl⟩
  apply Classical.byContradiction
  intro b
  obtain ⟨y,v,f,a,w⟩ := bounded_root x u
  have bound := Nat.le_trans (Nat.mul_le_mul_right (s^4)
    (show 300000^2*y ≤ 2^41*x by omega)) l
  obtain ⟨xs,n,d,g⟩ := cube_at y v f s
  have h : Nodes xs x (300000^2*y*s^4) := by
    refine ⟨d,fun z hz => ?_⟩
    obtain ⟨m,l',q⟩ := g z hz
    exact ⟨m,l',q.trans a⟩
  have := Nat.le_trans n (capacity p b h bound)
  omega

theorem strip {x d : Nat} (p : 0<x) (q : x≤2^d) :
    ∃ j ≤ d+1, run x j % 3 ≠ 0 ∧ run x j ≤ 2^(d+1) := by
  induction d generalizing x with
  | zero =>
    have : x=1 := by simp at q; omega
    subst x
    exact ⟨0,by decide,by decide,by decide⟩
  | succ d ih =>
    rw [Nat.pow_succ] at q
    by_cases e : x%2=0
    · have l : step x ≤ 2^d := by unfold step; split <;> omega
      obtain ⟨j,b,u,w⟩ := ih (step_pos x p) l
      exact ⟨j+1,by omega,u,by rw [run,Nat.pow_succ 2 (d+1)]; omega⟩
    · have w : 2*step x=3*x+1 := by unfold step; split <;> omega
      refine ⟨1,by omega,?_,?_⟩
      · rw [run,run]; omega
      · rw [run,run,Nat.pow_succ,Nat.pow_succ]; omega

/-- No earlier levels are required. The observation time T is arbitrary. -/
theorem amplify {x d T : Nat} (p : 0<x) (q : x≤2^d) (pos : 0<T)
    (few : count plus (2^(3*d+138)) T ≤ budget (3*d+138)) :
    Timed x (d+1+T) := by
  obtain ⟨j,b,u,w⟩ := strip p q
  let s := 2^((d+48)/2)
  have l : 2^41*run x j*s^4 ≤ 2^(3*d+138) := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ w)) ?_
    unfold s
    rw [← Nat.pow_add,← Nat.pow_mul,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have r : 2*count plus (2^(3*d+138)) T < s^3 := by
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 few) ?_
    unfold budget s
    rw [← Nat.pow_succ',← Nat.pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  obtain ⟨i,v,e⟩ := fast_of_count u pos l r
  exact ⟨j+i,by omega,by rw [run_add,e]⟩

theorem logarithmic (h : Estimate plus) {x d : Nat} (p : 0<x) (q : x≤2^d) :
    Timed x (97*d+4449) := by
  rw [show 97*d+4449=d+1+clock (3*d+138) by unfold clock; omega]
  exact amplify p q (by unfold clock; omega) (build h _).here

theorem finish (h : Estimate plus) : Conjecture := by
  intro x p
  obtain ⟨i,_,e⟩ := logarithmic h p (Nat.le_of_lt (Nat.lt_two_pow_self (n:=x)))
  exact rewind _ _ (by rw [e]; exact .one)

end Collatz.Distribution
