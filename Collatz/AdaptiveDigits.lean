import Collatz.Core

/-!
A prefix may select either the next numeral bit or the corresponding
shortcut parity. Integer weights avoid rounding in the mass identity.
-/

namespace Collatz.AdaptiveDigits

structure Model (B : Nat) where
  useParity : Nat → Nat → Bool
  weight : Nat → Nat → Bool → Nat
  total : ∀ k r, weight k r false + weight k r true = B

variable {B : Nat} (p : Model B)

def symbol (k x : Nat) : Bool :=
  if p.useParity k (x % 2^k) then decide (run x k % 2 = 1)
  else decide (x / 2^k % 2 = 1)

theorem flip (k x : Nat) : symbol p k (2^k + x) = !(symbol p k x) := by
  have h : 3^(odds x k) % 2 = 1 := by rw [Nat.pow_mod]; simp
  have he : run (x + 2^k) k = run x k + 3^(odds x k) := by
    simpa using affine x 1 k
  unfold symbol
  rw [Nat.add_comm (2^k), Nat.add_mod_right, he, Nat.add_div_right x (Nat.pow_pos (by decide))]
  split <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

def score : Nat → Nat → Nat
  | 0, _ => 1
  | k+1, x => score k (x % 2^k) * p.weight k (x % 2^k) (symbol p k x)

theorem siblings (k r : Nat) (hr : r < 2^k) :
    score p (k+1) r + score p (k+1) (2^k + r) = score p k r * B := by
  simp only [score, Nat.add_comm (2^k) r, Nat.add_mod_right, Nat.mod_eq_of_lt hr,
    ← Nat.mul_add]
  rw [Nat.add_comm r (2^k), flip]
  cases symbol p k r with
  | false => simp [p.total]
  | true => simp [Nat.add_comm (p.weight k r true), p.total]

private theorem pairs (k : Nat) (l : List Nat) (h : ∀ r ∈ l, r < 2^k) :
    (l.map (score p (k+1))).sum + (l.map (fun x => score p (k+1) (2^k+x))).sum =
      (l.map (score p k)).sum * B := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have a := siblings p k r (h r (by simp))
    have b := ih (fun x hx => h x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    omega

theorem mass (k : Nat) : ((List.range (2^k)).map (score p k)).sum = B^k := by
  induction k with
  | zero => simp [score]
  | succ k ih =>
    rw [Nat.pow_succ 2, Nat.mul_two, List.range_add, List.map_append,
      List.sum_append, List.map_map, Nat.pow_succ B, ← ih]
    exact pairs p k _ (fun _ hx => List.mem_range.mp hx)

end Collatz.AdaptiveDigits
