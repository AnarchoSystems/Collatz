/-!
# Finite checks for transfer stopping times

A successful stage at `m = D*k+r` costs `2*k+2` and advances to
`E*k+c r`. A residue with no offset stops the transfer at cost `k`.
The survival count uses the positive representatives from 1 through
`D*B^t` for `t` successful stages.
-/

namespace Collatz.Polymaps.TransferTail

def next (D E : Nat) (offset : Nat → Option Nat) (m : Nat) : Option Nat :=
  (offset (m % D)).map fun c => E * (m / D) + c

/-- In a defined branch, the successor residue depends only on the quotient modulo `D`. -/
def outgoing (D E : Nat) (offset : Nat → Option Nat) (r : Nat) : List Nat :=
  match offset r with
  | none => []
  | some c => (List.range D).filter fun s =>
      (List.range D).any fun k => (E * k + c) % D == s

def survives (D E : Nat) (offset : Nat → Option Nat) : Nat → Nat → Bool
  | 0, _ => true
  | t + 1, m =>
      match next D E offset m with
      | none => false
      | some n => survives D E offset t n

def survivalCount (D E B : Nat) (offset : Nat → Option Nat) (t : Nat) : Nat :=
  ((List.range' 1 (D * B ^ t)).filter (survives D E offset t)).length

/-- Fuel bounds the number of successes before a stop. A stop itself consumes no fuel. -/
def clock (D E : Nat) (offset : Nat → Option Nat) (fuel m : Nat) : Option Nat :=
  match next D E offset m with
  | none => some (m / D)
  | some n =>
      match fuel with
      | 0 => none
      | fuel + 1 => (clock D E offset fuel n).map fun rest => 2 * (m / D) + 2 + rest
termination_by structural fuel

/-- Residue zero has offset one. Every other residue stops. -/
def offsetAtZero (r : Nat) : Option Nat := if r = 0 then some 1 else none

theorem three_outgoing :
    (List.range 2).map (outgoing 2 3 offsetAtZero) = [[0, 1], []] := by decide

theorem five_outgoing :
    (List.range 2).map (outgoing 2 5 offsetAtZero) = [[0, 1], []] := by decide

theorem acyclic_outgoing :
    (List.range 4).map (outgoing 4 6 offsetAtZero) = [[1, 3], [], [], []] := by decide

theorem three_survival_counts :
    (List.range 6).map (survivalCount 2 3 2 offsetAtZero) = [2, 2, 2, 2, 2, 2] := by decide

theorem five_survival_counts :
    (List.range 6).map (survivalCount 2 5 2 offsetAtZero) = [2, 2, 2, 2, 2, 2] := by decide

theorem acyclic_survival_counts :
    (List.range 6).map (survivalCount 4 6 2 offsetAtZero) = [4, 2, 0, 0, 0, 0] := by decide

theorem three_clocks :
    (List.range' 1 8).map (clock 2 3 offsetAtZero 3) =
      [some 0, some 13, some 1, some 9, some 2, some 50, some 3, some 16] := by decide

theorem five_clocks :
    (List.range' 1 8).map (clock 2 5 offsetAtZero 3) =
      [some 0, some 50, some 1, some 11, some 2, some 46, some 3, some 20] := by decide

theorem acyclic_clocks :
    (List.range' 1 8).map (clock 4 6 offsetAtZero 1) =
      [some 0, some 0, some 0, some 5, some 1, some 1, some 1, some 9] := by decide

theorem clock_fuel_exhausted :
    clock 2 3 offsetAtZero 1 2 = none ∧
      clock 2 5 offsetAtZero 2 2 = none ∧
      clock 4 6 offsetAtZero 0 8 = none := by decide

end Collatz.Polymaps.TransferTail
