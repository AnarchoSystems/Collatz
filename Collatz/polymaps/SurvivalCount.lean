import Std

/-! Counting one period of a partial rational-base table by lifting its seeds. -/
namespace Collatz.Polymaps.SurvivalCount

structure Table where
  D : Nat
  E : Nat
  A : Nat
  B : Nat
  pos : 0 < D
  scale : E * B = D * A
  entry : Nat → Option Nat

variable (T : Table)

def step (x : Nat) : Option Nat :=
  (T.entry (x % T.D)).map fun c => T.E * (x / T.D) + c

def shift (k : Nat) (x : Option Nat) := x.map (· + k)

theorem step_shift (x k : Nat) :
    step T (x + T.D * k) = shift (T.E * k) (step T x) := by
  unfold step shift
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ T.pos]
  cases T.entry (x % T.D) <;> simp [Nat.mul_add, Nat.add_right_comm]

def run : Nat → Nat → Option Nat
  | 0, x => some x
  | t+1, x => (run t x).bind (step T)

theorem lift_seed (t x j : Nat) :
    run T t (x + T.D * T.B ^ t * j) =
      shift (T.D * T.A ^ t * j) (run T t x) := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [run, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_assoc _ T.B j, ih, run]
    have e : T.E * (T.B * (T.A ^ t * j)) = T.D * T.A ^ (t+1) * j := by
      rw [← Nat.mul_assoc, T.scale, Nat.pow_succ]
      ac_rfl
    cases run T t x with
    | none => rfl
    | some y =>
      have h : T.D * T.A ^ t * (T.B * j) = T.D * (T.B * (T.A ^ t * j)) := by ac_rfl
      rw [h, ← e]
      exact step_shift T y _

def total (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum

private theorem blocks (n b : Nat) (f : Nat → Nat) :
    total (n * b) f = total b (fun j => total n (fun x => f (x + n * j))) := by
  induction b with
  | zero => simp [total]
  | succ b ih =>
    unfold total at *
    rw [Nat.mul_succ, List.range_add, List.map_append, List.sum_append, ih,
      List.range_succ, List.map_append, List.sum_append]
    simp [List.map_map, Function.comp_def, Nat.add_comm]

/-- A weight of zero for stopped paths and an arbitrary terminal residue weight
for the others. Indicator weights count any designated set of end vertices. -/
def weight (w : Nat → Nat) : Option Nat → Nat
  | none => 0
  | some y => w (y % T.D)

theorem count_lifts (t : Nat) (w : Nat → Nat) :
    total (T.D * T.B ^ (t+1)) (fun x => weight T w (run T (t+1) x)) =
    total T.B (fun j => total (T.D * T.B ^ t) (fun x =>
      weight T w ((shift (T.D * T.A ^ t * j) (run T t x)).bind (step T)))) := by
  rw [Nat.pow_succ, ← Nat.mul_assoc, blocks]
  simp only [run, lift_seed]

/-- The B sibling extensions have distinct target residues. -/
theorem sibling_injective {d B A i j : Nat} (hd : 0 < d) (hc : B.Coprime A)
    (t y : Nat) (hi : i < B) (hj : j < B)
    (he : (y + d * A ^ (t+1) * i) % (d * B) =
          (y + d * A ^ (t+1) * j) % (d * B)) : i = j := by
  have aux : ∀ u v : Nat, u ≤ v → v < B →
      (y + d * A ^ (t+1) * u) % (d * B) =
      (y + d * A ^ (t+1) * v) % (d * B) → u = v := by
    intro u v huv hv eq
    obtain ⟨k, l, h⟩ := Nat.mod_eq_mod_iff.mp eq
    have div : d * B ∣ d * (A ^ (t+1) * (v-u)) := by
      refine ⟨k-l, ?_⟩
      rw [← Nat.mul_assoc, Nat.mul_sub, Nat.mul_sub, Nat.mul_comm (d * B) k,
        Nat.mul_comm (d * B) l]
      omega
    have gap := (hc.pow_right (t+1)).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left hd div)
    have hzero := Nat.mod_eq_zero_of_dvd gap
    rw [Nat.mod_eq_of_lt (by omega : v-u < B)] at hzero
    omega
  rcases Nat.le_total i j with h | h
  · exact aux i j h hj he
  · exact (aux j i h hi he.symm).symm

end Collatz.Polymaps.SurvivalCount
