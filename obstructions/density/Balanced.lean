import obstructions.density.Compression

/-!
Bound the eighth moment of the gap in odd counts over adjacent starts.
The two lifts either preserve the gap or move it by opposite unit steps.
-/
namespace Collatz.Balanced
open Compression Horizon Boundaries

def gap (x k : Nat) := (odds x k - odds (x+1) k) + (odds (x+1) k - odds x k)

def pot (t d : Nat) := (d^2+7*t)^4

theorem pair (t a b c : Nat) (s : b^2+c^2 = 2*(a^2+1))
    (d : b^2 = c^2+4*a ∨ c^2 = b^2+4*a) :
    pot t b + pot t c ≤ 2*pot (t+1) a := by
  let A := a^2+7*t+1
  have h : pot t b + pot t c = 2*A^4+48*A^2*a^2+32*(a^2)^2 := by
    unfold pot A
    rcases d with d|d <;> grind
  rw [h]
  have u : a^2 ≤ A := by unfold A; omega
  have w := Nat.mul_le_mul_left (48*A^2) u
  have v := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left u 2)
  rw [show pot (t+1) a = (A+6)^4 by unfold pot A; grind]
  grind


theorem step_bound (t k x : Nat) :
    pot t (gap x (k+1)) + pot t (gap (x+2^k) (k+1)) ≤ 2*pot (t+1) (gap x k) := by
  let a := gap x k
  let b := gap x (k+1)
  let c := gap (x+2^k) (k+1)
  have cases' : (b=a ∧ c=a) ∨ (a=0 ∧ b=1 ∧ c=1) ∨
      (b=a+1 ∧ a=c+1) ∨ (c=a+1 ∧ a=b+1) := by
    unfold a b c gap
    rw [Nat.add_right_comm x (2^k),Horizon.flip,Horizon.flip,odds_add,odds_add (x+1)]
    simp only [odds]
    omega
  change pot t b + pot t c ≤ 2*pot (t+1) a
  rcases cases' with ⟨e,f⟩|h
  · rw [e,f,← Nat.two_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  · apply pair <;> grind

theorem moment (t k : Nat) :
    total (fun x => pot t (gap x k)) 0 (2^k) ≤ 2^k*(7*(t+k))^4 := by
  induction k generalizing t with
  | zero => simp [total,pot,gap,odds]
  | succ k ih =>
    have w (m : Nat) : total (fun x => pot t (gap x (k+1))) 0 m +
        total (fun x => pot t (gap x (k+1))) (2^k) m ≤
        2*total (fun x => pot (t+1) (gap x k)) 0 m := by
      induction m with
      | zero => simp [total]
      | succ m hm =>
        have a := step_bound t k m
        rw [Nat.add_comm m] at a
        simp only [total,Nat.zero_add]
        omega
    rw [Nat.pow_succ,Nat.mul_two,split_total,Nat.zero_add,Nat.add_mul,← Nat.two_mul,
      show t+(k+1)=t+1+k by omega]
    exact Nat.le_trans (w _) (Nat.mul_le_mul_left _ (ih _))


noncomputable def kept (k x : Nat) := if (gap x k)^8 ≤ k^6 then edge x else 0

theorem discard (k : Nat) (p : 0<k) :
    k^2*changes (2^k) ≤ k^2*total (kept k) 0 (2^k) + 7^4*2^k := by
  have a (x : Nat) : k^6*edge x ≤ k^6*kept k x + pot 0 (gap x k) := by
    unfold kept
    split
    · omega
    · rename_i h
      simp only [pot,Nat.mul_zero,Nat.add_zero,Nat.zero_add,← Nat.pow_mul]
      change k^6*edge x ≤ gap x k ^ 8
      unfold edge diff
      split <;> simp <;> omega
  have b := sum_mono 0 (2^k) a
  rw [sum_scale,sum_plus,sum_scale] at b
  have m := moment 0 k
  rw [Nat.zero_add,Nat.mul_pow] at m
  have w := Nat.le_trans b (Nat.add_le_add_left m _)
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos p (n:=4))
  unfold changes
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc (k^4) (k^2),← Nat.pow_add]
  exact Nat.le_trans w (Nat.le_of_eq (by ac_rfl))

theorem forced (density : LogGap.DensityInput) (no : ¬ Conjecture) (B : Nat) :
    ∃ k ≥ B, ∃ xs, Packet k (2^(k/256)) xs ∧
      ∀ x ∈ xs, (gap x k)^8 ≤ k^6 ∧ color x ≠ color (x+1) := by
  obtain ⟨k,h,w⟩ := force_many (12*1024^4+7^4) density no (B+1)
  have ex : ∃ xs, Repeated (kept k) k (2^(k/256)) xs := by
    apply Classical.byContradiction
    intro e
    have u (x) : kept k x ≤ 1 := by unfold kept edge diff; grind
    have s := sparse_count _ u k e
    rw [Nat.add_mul] at w
    exact Nat.not_lt_of_ge (Nat.le_trans (discard k (by omega)) (Nat.add_le_add_right s _)) w
  obtain ⟨xs,d,l,g,s⟩ := ex
  refine ⟨k,by omega,xs,⟨d,l,?_,s⟩,?_⟩
  · intro x hx
    obtain ⟨hi,lo,a,b,_⟩ := g x hx
    exact ⟨lo,hi,a,b⟩
  · intro x hx
    have u := (g x hx).2.2.2.2
    unfold kept edge diff at u
    split at u <;> grind


def Test := ∃ B : Nat, ∀ k ≥ B, ∀ xs, Packet k (2^(k/256)) xs →
  (∀ x ∈ xs, (gap x k)^8 ≤ k^6) →
  ∃ x ∈ xs, ∃ T, joins (run x k) (run (x+1) k) T = true

theorem balanced_iff (density : LogGap.DensityInput) : Conjecture ↔ Test := by
  constructor
  · intro yes
    obtain ⟨B,h⟩ := (packet_iff density).mp yes
    exact ⟨B,fun k l xs g _ => h k l xs g⟩
  · rintro ⟨B,h⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨k,l,xs,g,s⟩ := forced density no B
    obtain ⟨x,hx,T,m⟩ := h k l xs g (fun y hy => (s y hy).1)
    have w := join_color m
    rw [invariant,invariant] at w
    exact (s x hx).2 w

/-- Beyond this cutoff the gap used by Delay.apart is too large. -/
theorem excludes_linear {x n : Nat} (p : 2^40 < n)
    (h : odds (x+1) (65536*n) + 4*n ≤ odds x (65536*n)) :
    ¬ (gap x (65536*n))^8 ≤ (65536*n)^6 := by
  intro small
  have b : 4*n ≤ gap x (65536*n) := by unfold gap; omega
  have w := Nat.le_trans (Nat.pow_le_pow_left b 8) small
  rw [Nat.mul_pow,Nat.mul_pow,show n^8=n^2*n^6 from Nat.pow_add n 2 6,← Nat.mul_assoc] at w
  have z := Nat.le_of_mul_le_mul_right w (Nat.pow_pos (by omega : 0<n))
  have a := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left p (by decide : 2≠0)) (by decide : 0<4^8)
  exact Nat.not_lt_of_ge z (by exact a)

end Collatz.Balanced
