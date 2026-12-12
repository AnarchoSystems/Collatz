import obstructions.transport.Energy

/-!
Partition each trajectory into consecutive windows. Charge only pairs
where both halves have more than 21 odd steps per 40 steps.
-/
namespace Collatz.Persistence
open Energy TopBit Boundaries

def excess (t x : Nat) := 40*odds x t - 21*t
def score (t x : Nat) := (excess t x)^2
def overlap (width x : Nat) := let t := width/2; min (score t x) (score t (run x t))

def windows (f : Nat → Nat → Nat) (t n x : Nat) :=
  total (fun i => f t (run x (t*i))) 0 n

def blocks (f : Nat → Nat → Nat) (k j : Nat) :=
  total (windows f (2^j) (2^(k-j))) 1 (2^k)

def Test := ∃ C : Nat, ∀ L, ∃ k ≥ L, ∀ j < k,
  blocks overlap k (j+1) ≤ C*2^k*2^k

theorem signal : Signal score := by
  intro x k t p q bad l
  have := bias (t:=t) p q bad
  have h := Nat.pow_le_pow_left (show t ≤ 18*excess t x by unfold excess; omega) 2
  rw [Nat.mul_pow] at h
  exact h

theorem split_cost (t x : Nat) :
    2*score (t*2) x ≤ 3*(score t x + score t (run x t)) + 3*overlap (t*2) x := by
  have aux (a b : Nat) (p : a≤b) : 2*(a+b)^2 ≤ 3*(a^2+b^2)+3*min (a^2) (b^2) := by
    rw [Nat.min_eq_left (Nat.pow_le_pow_left p 2)]
    rcases Nat.le_total (2*a) b with l|l
    · obtain ⟨z,e⟩ := Nat.exists_eq_add_of_le l
      rw [e]; grind
    · have h : (2*a-b)+b=2*a := by omega
      have g : (2*a-b)^2 + 2*(a+b)^2 = 3*(a^2+b^2)+3*a^2 := by grind
      omega
  have w : excess (t*2) x ≤ excess t x + excess t (run x t) := by
    unfold excess
    rw [Nat.mul_two,odds_add]
    omega
  simp only [overlap,Nat.mul_div_cancel _ (by decide : 0<2),score]
  refine Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left w 2)) ?_
  rcases Nat.le_total (excess t x) (excess t (run x t)) with h|h
  · exact aux _ _ h
  · rw [Nat.add_comm (excess t x),Nat.add_comm ((excess t x)^2),Nat.min_comm]
    exact aux _ _ h


theorem adjacent (t n x : Nat) :
    2*windows score (t*2) n x ≤ 3*windows score t (n*2) x +
      3*windows overlap (t*2) n x := by
  unfold windows
  rw [halves]
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have a := split_cost t (run x (t*(2*n)))
    rw [← run_add,← Nat.mul_succ,Nat.succ_eq_add_one] at a
    simp only [total,Nat.zero_add,Nat.mul_assoc t 2 n]
    omega

theorem level (k j : Nat) (p : j<k) :
    2*blocks score k (j+1) ≤ 3*blocks score k j + 3*blocks overlap k (j+1) := by
  have a := sum_mono 1 (2^k) (adjacent (2^j) (2^(k-(j+1))))
  rw [sum_scale,sum_plus,sum_scale,sum_scale,← Nat.pow_succ,← Nat.pow_succ,
    show (k-(j+1)).succ=k-j by omega] at a
  exact a

theorem initial (k : Nat) : blocks score k 0 ≤ 361*2^k*2^k := by
  have a (x : Nat) : windows score 1 (2^k) x ≤ 2^k*361 := by
    have h (y : Nat) : score 1 y ≤ 361 := by
      have := odds_le y 1
      exact Nat.pow_le_pow_left (by unfold excess; omega : excess 1 y ≤ 19) 2
    simpa only [windows,sum_constant] using sum_mono 0 (2^k) (fun i => h (run x (1*i)))
  have w := sum_mono 1 (2^k) a
  rw [sum_constant] at w
  exact Nat.le_trans w (Nat.le_of_eq (by ac_rfl))

theorem terminal (k : Nat) :
    blocks score k k = total (score (2^k)) 1 (2^k) := by
  simp [blocks,show windows score (2^k) 1 = score (2^k) by funext x; simp [windows,total,run]]


theorem propagate {k C : Nat} (h : ∀ j < k, blocks overlap k (j+1) ≤ C*2^k*2^k) :
    total (score (2^k)) 1 (2^k) ≤ (361+3*C)*2^k*3^k := by
  let R := C*2^k*2^k
  let U := (361+3*C)*2^k*2^k
  have a (j : Nat) (p : j ≤ k) :
      2^j*(blocks score k j + 3*R) ≤ 3^j*U := by
    induction j with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul]
      unfold R U
      rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 3,Nat.mul_assoc 3]
      exact Nat.add_le_add_right (initial k) _
    | succ j ih =>
      have u := level k j p
      have v : blocks overlap k (j+1) ≤ R := h j p
      have w : 2*(blocks score k (j+1)+3*R) ≤ 3*(blocks score k j + 3*R) := by omega
      rw [Nat.pow_succ,Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc 3]
      refine Nat.le_trans (Nat.mul_le_mul_left _ w) ?_
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left 3 (ih (by omega))
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=k))
  rw [← terminal]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ (3*R))) ?_
  exact Nat.le_trans (a k (Nat.le_refl k)) (Nat.le_of_eq (by unfold U; ac_rfl))

theorem of_test (test : Test) : Conjecture := by
  apply Classical.byContradiction
  intro no
  obtain ⟨C,h⟩ := test
  obtain ⟨L,large⟩ := detect_signal score signal no (361+3*C)
  obtain ⟨k,p,b⟩ := h L
  exact Nat.not_lt_of_ge (propagate b) (large k p)


end Collatz.Persistence
