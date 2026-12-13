import Collatz.polymaps.OddFactor
import Collatz.polymaps.ThreeBits

/-! Reachability in divisor chains with finitely bounded zeroes. -/
namespace Collatz.Polymaps.ChainReach

open OnePrime OddFactor

variable {h : Nat → Nat} {H : Nat}

/-- A low odd part after one step implies a low odd part before it.
Only a zero of h could destroy monotonicity on the odd branch. -/
private theorem before (nz : ∀ z, z%2=1 → H<z → 0<h z)
    {x L : Nat} (hl : H≤L) (small : oddPart (T h x)≤L) : oddPart x≤L := by
  by_cases e : x%2=0
  · rwa [T_even h e,oddPart_even e] at small
  have o : x%2=1 := by omega
  rw [oddPart_odd o]
  by_cases l : H<x
  · rw [oddPart_T_odd h o] at small
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (oddPart_pos (nz x o l))) small
  omega

/-- Scan original steps, including the initial and intervening halvings. -/
def search (h : Nat → Nat) (H x y : Nat) :=
  Rank.hits (T h) id (max x (peak (T h) (max H y))) x y

theorem correct (nz : ∀ z, z%2=1 → H<z → 0<h z) (x y : Nat) :
    search h H x y = true ↔ Reaches (T h) x y := by
  apply Rank.reach_of_prefix (fun _ => Nat.le_refl _)
  intro n eq
  have small : ∀ i≤n, oddPart (iter (T h) i x) ≤ max H y := by
    have back (d : Nat) (i : Nat) (e : i+d=n) :
        oddPart (iter (T h) i x) ≤ max H y := by
      induction d generalizing i with
      | zero =>
        rw [show i=n by omega,eq]
        exact Nat.le_trans (oddPart_le _) (Nat.le_max_right ..)
      | succ d ih =>
        have a := ih (i+1) (by omega)
        rw [iter_succ'] at a
        exact before nz (Nat.le_max_left ..) a
    exact fun i l => back (n-i) i (by omega)
  intro i hi
  induction i with
  | zero => exact Nat.le_max_left ..
  | succ i ih =>
    rw [iter_succ']
    by_cases e : iter (T h) i x % 2=0
    · rw [T_even h e]
      exact Nat.le_trans (Nat.div_le_self _ _) (ih (by omega))
    have l := small i (by omega)
    rw [oddPart_odd (by omega)] at l
    exact Nat.le_trans (le_peak (T h) l) (Nat.le_max_right ..)

/-- Both minus-sign cases, with zero and one allowed as targets. -/
theorem minus {a : Nat} (ok : a=1 ∨ a=3) (x y : Nat) :
    search (ThreeBits.h a) 1 x y = true ↔ Reaches (T (ThreeBits.h a)) x y := by
  apply correct
  intro z o l
  unfold ThreeBits.h
  rcases ok with rfl|rfl <;> omega

theorem plus {c : Nat} (hc : 0<c) (x y : Nat) :
    search (hlin c) 0 x y = true ↔ Reaches (T (hlin c)) x y :=
  correct (fun z o _ => hlin_pos hc z o) x y

/-- On the very same map, point reachability is decidable while the
eventual-periodicity predicate can represent any existential Bool test. -/
theorem separation (halts : Nat → Nat → Bool) :
    (∀ x y, search (haltH halts) 0 x y = true ↔ Reaches (T (haltH halts)) x y) ∧
    (∀ n, (∃ m p, 0<p ∧ orbit (haltH halts) (6*n+1) (m+p) =
      orbit (haltH halts) (6*n+1) m) ↔ ∃ i, halts n i = true) :=
  ⟨correct (fun z o _ => haltH_pos halts z o),halting_reduction halts⟩

example : search (ThreeBits.h 1) 1 4 0 = true := by decide
example : search (ThreeBits.h 3) 1 4 0 = false := by decide
example : search (ThreeBits.h 1) 1 5 10 = true := by decide
example : search (ThreeBits.h 1) 1 5 3 = false := by decide

end Collatz.Polymaps.ChainReach
