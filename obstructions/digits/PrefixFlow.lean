import Collatz.Powers
import obstructions.digits.DigitGrid
import Collatz.Growth

namespace Collatz.PrefixFlow
open DigitGrid

/-- Apply f to each nonempty leading base-b string, read as a number. -/
def scan (b : Nat) (f : Nat → Nat) (x : Nat) : Nat :=
  if 1<b ∧ 0<x then f x + scan b f (x/b) else 0
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem erase (b : Nat) (f : Nat → Nat) : scan b f 0=0 := by
  rw [scan]; simp

theorem peel {b : Nat} (pb : 1<b) {f : Nat → Nat} (z : f 0=0) (x : Nat) :
    scan b f x=f x+scan b f (x/b) := by
  by_cases c : x=0
  · simp [c,z]
  rw [scan,ite_eq_left ⟨pb,by omega⟩]

def gridSum (f : Nat → Nat) (x : Nat) := scan 2 (scan 3 f) x

theorem rows (f : Nat → Nat) (x : Nat) :
    gridSum f x=scan 3 f x+gridSum f (x/2) := peel (by decide) (erase ..) x

theorem columns {f : Nat → Nat} (z : f 0=0) (x : Nat) :
    gridSum f x=scan 2 f x+gridSum f (x/3) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases c : x=0
    · simp [c,erase]
    have e := ih (x/2) (by omega)
    rw [rows,e,peel (by decide : 1<3) z,peel (by decide : 1<2) z x,
      rows f (x/3),show x/2/3=x/3/2 by omega]
    omega

def Local (F : Nat → Nat) :=
  (∀ x, x%2=0 → F x=x/2) ∧ (∀ x, x%2=1 → F x/3=x/2)

theorem ordinary : Local step := by
  constructor <;> intro x h <;> unfold step <;> split <;> omega

theorem mirror : Local Mirror.step := by
  constructor <;> intro x h <;> unfold Mirror.step <;> split <;> omega

variable {F f : Nat → Nat}

def out (F f : Nat → Nat) (x : Nat) := x%2 * scan 2 f (F x)

theorem move (a : Local F) (z : f 0=0) (x : Nat) :
    gridSum f (F x)+scan 3 f x=gridSum f x+out F f x := by
  unfold out
  rw [rows f x]
  rcases Nat.mod_two_eq_zero_or_one x with e|e
  · rw [e,Nat.zero_mul,a.1 x e]; omega
  rw [columns z (F x),a.2 x e,e,Nat.one_mul]; omega

def walk (F : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | t+1 => walk F (F x) t

theorem flow (a : Local F) (z : f 0=0) (x t : Nat) :
    gridSum f (walk F x t)+DigitGrid.total F (scan 3 f) x t=gridSum f x+DigitGrid.total F (out F f) x t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [walk,DigitGrid.total,DigitGrid.total]
    have := ih (F x)
    have := move a z x
    omega

theorem run_eq (x t : Nat) : walk step x t=run x t := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih => exact ih _

theorem cycle {x t : Nat} (ret : run x t=x) (z : f 0=0) :
    DigitGrid.total step (scan 3 f) x t=DigitGrid.total step (out step f) x t := by
  have h := flow ordinary z x t
  rw [run_eq,ret] at h
  omega

open Windows

/-- Each sufficiently large x contains q at some mixed truncation,
using only a bounded number of ternary deletions. -/
theorem hit (q : Nat) (pq : 0<q) :
    ∃ B R, ∀ x≥R, ∃ i j : Nat, j≤B ∧ x/3^j/2^i=q := by
  obtain ⟨e,j,l,c⟩ := ratio (q+1)
  have pa : 0<3^j := Nat.pow_pos (by decide)
  have close : q*2^e<(q+1)*3^j := by
    unfold Close at c
    rw [Nat.succ_mul,Nat.succ_mul (q+1)] at c
    omega
  refine ⟨j*3^j,2^(e*3^j)*q,fun x h => ?_⟩
  let r := (x/q).log2
  have high := (Nat.le_div_iff_mul_le pq).mpr h
  have pn : x/q ≠ 0 := by have := Nat.two_pow_pos (e*3^j); omega
  have rlow : e*3^j≤r := (Nat.le_log2 pn).mpr high
  have lo : 2^r*q≤x := (Nat.le_div_iff_mul_le pq).mp (Nat.log2_self_le pn)
  have hi : x<2^(r+1)*q := (Nat.div_lt_iff_lt_mul pq).mp Nat.lt_log2_self
  obtain ⟨k,b,u,v⟩ := crossing _ _ (2^(r+1)*q) x pa l (Nat.le_of_lt hi)
    (by rw [Nat.pow_succ',Nat.mul_assoc]; omega)
  obtain ⟨i,g⟩ := Nat.exists_eq_add_of_le
    (by have := Nat.mul_le_mul_left e b; omega : e*k≤r+1)
  refine ⟨i,j*k,Nat.mul_le_mul_left _ b,?_⟩
  rw [← Nat.pow_mul,← Nat.pow_mul,g,Nat.pow_add] at u v
  let D := 3^(j*k)*2^i
  have eq : 3^(j*k)*(2^(e*k)*2^i*q)=2^(e*k)*(q*D) := by unfold D; ac_rfl
  rw [eq] at u v
  have p := Nat.two_pow_pos (e*k)
  have left := Nat.le_of_mul_le_mul_left u p
  rw [Nat.mul_assoc,Nat.mul_assoc (2^(e*k))] at v
  have m := Nat.le_of_mul_le_mul_left v p
  have pd : 0<D := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.two_pow_pos i)
  have right : x < (q+1)*D := by
    apply Nat.lt_of_mul_lt_mul_right (a:=3^j)
    apply Nat.lt_of_le_of_lt m
    rw [Nat.mul_right_comm,Nat.mul_right_comm (q+1)]
    exact Nat.mul_lt_mul_of_pos_right close pd
  rw [Nat.div_div_eq_div_mul]
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul pd).mpr right))
    ((Nat.le_div_iff_mul_le pd).mpr left)

theorem inside (z : f 0=0) (x i : Nat) : f (x/2^i)≤scan 2 f x := by
  induction i generalizing x with
  | zero => rw [Nat.pow_zero,Nat.div_one,peel (by decide) z]; omega
  | succ i ih =>
    rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,peel (by decide) z x]
    exact Nat.le_trans (ih _) (Nat.le_add_left ..)

theorem tail (z : f 0=0) (x b : Nat) : gridSum f (x/3^b) ≤ gridSum f x := by
  induction b generalizing x with
  | zero => simp
  | succ b ih =>
    rw [Nat.pow_succ',← Nat.div_div_eq_div_mul,columns z x]
    exact Nat.le_trans (ih _) (Nat.le_add_left ..)

theorem layers (z : f 0=0) (x i j B : Nat) (l : j≤B) :
    f (x/3^j/2^i) + gridSum f (x/3^(B+1)) ≤ gridSum f x := by
  have t := tail z x j
  rw [columns z (x/3^j)] at t
  apply Nat.le_trans _ t
  apply Nat.add_le_add (inside z _ _)
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_succ l)
  change B+1=j+1+k at e
  rw [e,Nat.pow_add,Nat.pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
  exact tail z _ _

/-- Every nonzero nonnegative weight has a grid potential tending to infinity. -/
theorem cofinal (z : f 0=0) {q : Nat} (pq : 0<f q) (L : Nat) :
    ∃ R, ∀ x≥R, L≤gridSum f x := by
  have p : 0<q := by
    by_cases l : q=0
    · rw [l,z] at pq; omega
    omega
  obtain ⟨B,A,h⟩ := hit q p
  induction L with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ L ih =>
    obtain ⟨R,g⟩ := ih
    refine ⟨A+R*3^(B+1),fun x b => ?_⟩
    obtain ⟨i,j,l,e⟩ := h x (by omega)
    have m := layers z x i j B l
    rw [e] at m
    have := g (x/3^(B+1)) ((Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr (by omega))
    omega

theorem escape {x q : Nat} (esc : Escapes x) (z : f 0=0) (p : 0<f q) (L : Nat) :
    ∃ T, ∀ t≥T,
      DigitGrid.total step (scan 3 f) x t + L ≤ DigitGrid.total step (out step f) x t := by
  obtain ⟨R,h⟩ := cofinal z p (L+gridSum f x)
  obtain ⟨T,g⟩ := esc.eventually R
  refine ⟨T,fun t l => ?_⟩
  have a := flow ordinary z x t
  rw [run_eq] at a
  have := h _ (g t l)
  omega

end Collatz.PrefixFlow
