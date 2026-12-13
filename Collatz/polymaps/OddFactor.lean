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

/-- A high odd return need only grow strictly. It is irrelevant how
many divisions by two precede the next odd state. -/
theorem certificate (even : ∀ x, x%2=0 → F x=x/2)
    (grow : ∀ x, x%2=1 → H<x → x<oddPart (F x)) :
    Rank.Certificate F (rank F) (base F (H+1)) := by
  refine ⟨fun x => Nat.le_max_left ..,?_⟩
  intro x high up
  have inside : 2*F x ≤ base F (oddPart (F x)) := by
    by_cases e : x%2=0
    · rw [even x e] at up ⊢
      unfold rank at up
      omega
    · have o : x%2=1 := by omega
      by_cases l : H<x
      · have b := base_mono (F:=F) (grow x o l)
        change base F (x+1) ≤ _ at b
        rw [base] at b
        omega
      have b := base_mono (F:=F) (show x+1≤H+1 by omega)
      rw [base] at b
      unfold rank at high
      omega
  generalize F x = y at high inside ⊢
  have h : H < oddPart y := by
    apply Nat.lt_of_not_ge
    intro le
    have := base_mono (F:=F) (show oddPart y≤H+1 by omega)
    unfold rank at high
    omega
  by_cases e : y%2=0
  · have := oddPart_le y
    rw [even y e]
    unfold rank
    rw [oddPart_even e]
    omega
  · have o : y%2=1 := by omega
    rw [oddPart_odd o] at h
    have b := base_mono (F:=F) (grow y o h)
    change base F (y+1) ≤ _ at b
    rw [base] at b
    unfold rank
    rw [oddPart_odd o]
    rw [oddPart_odd o] at inside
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

end Collatz.Polymaps.OddFactor
