/-!
An exact finite clock identity with signed residue corrections.
The last cost is the quotient at the stopped value.
-/

namespace Collatz.Polymaps.TransferClock

/-- A trace records the input, terminal value, total time and signed
correction including the remainder of the stopped value. No path-count
premise is needed for this identity. -/
inductive Trace (D E : Nat) : Nat → Nat → Nat → Int → Prop where
  | stop (k r : Nat) (hr : r < D) :
      Trace D E (D*k+r) (D*k+r) k (-((E : Int)-D)*r)
  | next {k r c z t : Nat} {s : Int} (hr : r < D) (hc : r < c)
      (rest : Trace D E (E*k+c) z t s) :
      Trace D E (D*k+r) z (2*k+2+t)
        (2*(D : Int)*((E : Int)-D+r-c)+s)

theorem telescope {D E x z t : Nat} {s : Int} (h : Trace D E x z t s) :
    (D : Int)*(E-D : Int)*t = (E+D : Int)*z - 2*(D : Int)*x + s := by
  induction h with
  | stop k r hr =>
    simp only [Int.natCast_add, Int.natCast_mul]
    grind
  | next hr hc rest ih =>
    simp only [Int.natCast_add, Int.natCast_mul] at *
    grind

end Collatz.Polymaps.TransferClock
