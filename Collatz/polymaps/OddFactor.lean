import Collatz.polymaps.Rank
import Collatz.polymaps.Polymaps

/-! A rank for unbounded strings of halvings. -/
namespace Collatz.Polymaps.OddFactor
open OnePrime

/-- Separate consecutive odd-part levels by enough room for an entire
descent from T x. This need not be a tight or fast implementation. -/
def base (F : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => base F n + 2*F n + 2

def rank (F : Nat → Nat) (x : Nat) :=
  max x (base F (oddPart x) - x)

variable {F : Nat → Nat} {H : Nat}

theorem base_mono {u v : Nat} (h : u≤v) : base F u ≤ base F v := by
  induction v with
  | zero => rw [show u=0 by omega]; exact Nat.le_refl _
  | succ v ih =>
    by_cases e : u=v+1
    · rw [e]; exact Nat.le_refl _
    have := ih (by omega)
    rw [base]
    omega

def liftRank (G : Nat → Nat) (x : Nat) := max x (G (oddPart x) - x)

theorem lift_certificate {G : Nat → Nat} {K : Nat}
    (even : ∀ x, x%2=0 → F x=x/2)
    (low : ∀ x, x≤H → G x≤K ∧ F x≤K)
    (grow : ∀ x, x%2=1 → H<x → G x + 2*F x < G (oddPart (F x))) :
    Rank.Certificate F (liftRank G) K := by
  refine ⟨fun x => Nat.le_max_left ..,?_⟩
  intro x high up
  have inside : 2*F x ≤ G (oddPart (F x)) := by
    by_cases e : x%2=0
    · rw [even x e] at up ⊢
      unfold liftRank at up
      omega
    · have o : x%2=1 := by omega
      by_cases l : H<x
      · have := grow x o l
        omega
      have := low x (by omega)
      unfold liftRank at high
      omega
  generalize F x = y at high inside ⊢
  have h : H < oddPart y := by
    apply Nat.lt_of_not_ge
    intro le
    have := low (oddPart y) le
    unfold liftRank at high
    omega
  by_cases e : y%2=0
  · have := oddPart_le y
    rw [even y e]
    unfold liftRank
    rw [oddPart_even e]
    omega
  · have o : y%2=1 := by omega
    rw [oddPart_odd o] at h
    have := grow y o h
    unfold liftRank
    rw [oddPart_odd o]
    rw [oddPart_odd o] at inside
    omega

/-- A high odd return need only grow strictly. It is irrelevant how
many divisions by two precede the next odd state. -/
theorem certificate (even : ∀ x, x%2=0 → F x=x/2)
    (grow : ∀ x, x%2=1 → H<x → x<oddPart (F x)) :
    Rank.Certificate F (rank F) (base F (H+1)) := by
  apply lift_certificate (H:=H) (G:=base F) even
  · intro x l
    have := base_mono (F:=F) (show x+1≤H+1 by omega)
    rw [base] at this
    omega
  · intro x o l
    have b := base_mono (F:=F) (grow x o l)
    change base F (x+1) ≤ _ at b
    rw [base] at b
    omega

theorem by_factor (even : ∀ x, x%2=0 → F x=x/2)
    (factor : ∀ x, x%2=1 → H<x →
      ∃ a b, x<a ∧ a%2=1 ∧ 0<b ∧ F x=a*b) :
    Rank.Certificate F (rank F) (base F (H+1)) := by
  apply certificate even
  intro x p h
  obtain ⟨a,b,l,o,u,e⟩ := factor x p h
  rw [e,oddPart_mul o]
  exact Nat.lt_of_lt_of_le l (Nat.le_mul_of_pos_right _ (oddPart_pos u))

/-- The factor 4k+1 survives every halving. The other factor k can
supply arbitrarily long runs of even values. -/
def exampleMap (x : Nat) :=
  if x%2=0 then x/2 else (4*(x/2)+1)*(x/2)

theorem example_cert : Rank.Certificate exampleMap (rank exampleMap) (base exampleMap 2) := by
  apply by_factor (H:=1)
  · intro x e; simp [exampleMap,e]
  · intro x o l
    exact ⟨4*(x/2)+1,x/2,by omega,by omega,by omega,by simp [exampleMap,o]⟩

/-- Run on the original map so that even targets are not skipped. -/
def decideBoth (F : Nat → Nat) (H x y : Nat) : Bool × Bool :=
  let M := max (base F (H+1)) (max (rank F x) (rank F y))
  (Rank.bounded F (rank F) M x, Rank.hits F (rank F) M x y)

theorem decide_correct (even : ∀ x, x%2=0 → F x=x/2)
    (grow : ∀ x, x%2=1 → H<x → x<oddPart (F x)) (x y : Nat) :
    ((decideBoth F H x y).1 = true ↔ EvPeriodic F x) ∧
    ((decideBoth F H x y).2 = true ↔ Reaches F x y) := by
  have cert := certificate even grow
  unfold decideBoth
  exact ⟨Rank.periodic_correct cert (by omega) (by omega),
    Rank.reach_correct cert (by omega) (by omega) (by omega)⟩

def peak (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => max (peak f n) (f (n+1))

theorem le_peak {x n : Nat} (f : Nat → Nat) (le : x≤n) : f x ≤ peak f n := by
  induction n with
  | zero => rw [show x=0 by omega,peak]; exact Nat.le_refl _
  | succ n ih =>
    rw [peak]
    by_cases h : x=n+1
    · rw [h]; exact Nat.le_max_right ..
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_left ..)

def budget (F L : Nat → Nat) (x : Nat) := base (peak F) (L x)

/-- A computable level increasing at high odd returns suffices, even
if the actual odd values sometimes decrease. -/
theorem by_level {L : Nat → Nat} (even : ∀ x, x%2=0 → F x=x/2)
    (dom : ∀ x, x≤L x)
    (rise : ∀ x, x%2=1 → H<x → L x < L (oddPart (F x))) :
    Rank.Certificate F (liftRank (budget F L)) (base (peak F) (peak L H + 1)) := by
  apply lift_certificate (H:=H) even
  · intro x l
    have a := le_peak L l
    have h := base_mono (F:=peak F) (show L x+1≤peak L H+1 by omega)
    rw [base] at h
    have := le_peak F (dom x)
    unfold budget
    omega
  · intro x o l
    have h := base_mono (F:=peak F) (rise x o l)
    change base (peak F) (L x+1) ≤ _ at h
    rw [base] at h
    have := le_peak F (dom x)
    unfold budget
    omega

/-- Above the exceptional small inputs the odd update is
(2k−1)(k−a), a=0 or 1. At x=1 take the actual polynomial value a. -/
def dropMap (a x : Nat) :=
  if x%2=0 then x/2 else if x=1 then a else (x-2)*(x/2-a)

def level (a x : Nat) := if oddPart (x/2-a)=1 then x else x+3

theorem drop_cert (a : Nat) (ha : a≤1) :
    Rank.Certificate (dropMap a) (liftRank (budget (dropMap a) (level a)))
      (base (peak (dropMap a)) (peak (level a) 11 + 1)) := by
  apply by_level (H:=11)
  · intro x e; simp [dropMap,e]
  · intro x; unfold level; split <;> omega
  intro x o h
  have p : 0<x/2-a := by omega
  rw [dropMap,ite_eq_right (by omega),ite_eq_right (by omega),
    oddPart_mul (show (x-2)%2=1 by omega)]
  by_cases e : oddPart (x/2-a)=1
  · have even : (x/2-a)%2=0 := by
      by_cases k : (x/2-a)%2=1
      · rw [oddPart_odd k] at e; omega
      omega
    have next : (x-2)/2-a=(x/2-a)-1 := by omega
    rw [e,Nat.mul_one,level,ite_eq_left e,level,next,
      oddPart_odd (show (x/2-a-1)%2=1 by omega),ite_eq_right (by omega)]
    omega
  · have b := oddPart_pos p
    have l := Nat.mul_le_mul_left (x-2) (show 2≤oddPart (x/2-a) by omega)
    unfold level
    split <;> split <;> omega

end Collatz.Polymaps.OddFactor
