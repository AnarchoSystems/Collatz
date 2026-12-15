import Collatz.Core

namespace Collatz.VisitorClock

/-- No visitor from a smaller positive start through clock k. -/
def Protected (x t k : Nat) : Prop :=
  ∀ z, 0 < z → z < x → ∀ i, i ≤ k → run z i ≠ run x t

def Arrival (x t k w s : Nat) : Prop :=
  Protected x t k ∧ 0 < w ∧ w < x ∧ k < s ∧ run w s = run x t ∧
  ∀ i, 0 < i → i ≤ s → x ≤ run w i

theorem lastBelow {z x m : Nat} (hz : 0 < z) (lt : z < x) (hi : x ≤ run z m) :
    ∃ w s, 0 < w ∧ w < x ∧ run w s = run z m ∧
      ∀ i, 0 < i → i ≤ s → x ≤ run w i := by
  induction m using Nat.strongRecOn generalizing z with
  | ind m ih =>
    by_cases h : ∃ i, 0 < i ∧ i ≤ m ∧ run z i < x
    · obtain ⟨i, hp, hl, hs⟩ := h
      have e : run (run z i) (m-i) = run z m := by
        rw [← run_add, Nat.add_sub_of_le hl]
      obtain ⟨w,s,a,b,c,d⟩ := ih (m-i) (by omega) (run_pos z i hz) hs (e.symm ▸ hi)
      exact ⟨w,s,a,b,c.trans e,d⟩
    exact ⟨z,m,hz,lt,rfl,fun i hp hl =>
      Nat.le_of_not_gt (fun hs => h ⟨i,hp,hl,hs⟩)⟩

theorem encode {x t k z m : Nat} (p : Protected x t k)
    (hz : 0 < z) (lt : z < x) (eq : run z m = run x t) :
    ∃ w s, Arrival x t k w s := by
  have hi : x ≤ run z m := by
    rw [eq]
    exact Nat.le_of_not_gt (fun h => p _ (run_pos x t (by omega)) h 0
      (Nat.zero_le _) rfl)
  obtain ⟨w,s,a,b,c,d⟩ := lastBelow hz lt hi
  exact ⟨w,s,p,a,b,Nat.lt_of_not_ge (fun h => p w a b s h (c.trans eq)),
    c.trans eq,d⟩

theorem floor {x t k w s : Nat} (a : Arrival x t k w s) :
    x ≤ 2*w ∧ ∀ j ≤ k, w ≤ run w j := by
  obtain ⟨_, hw, lt, h, _, b⟩ := a
  constructor
  · have u := b 1 (by decide) (by omega)
    change x ≤ step w at u
    unfold step at u
    split at u <;> omega
  · intro j hj
    by_cases g : j = 0
    · subst j; exact Nat.le_refl w
    exact Nat.le_trans (Nat.le_of_lt lt) (b j (by omega) (by omega))

/-- All arrival clocks at a given last visitor lie in a short interval
if each observed path falls below half its start by k. -/
theorem span {x y t k w s r : Nat} (ht : t ≤ k) (a : Arrival x t k w s)
    (b : Arrival y t k w r) (drop : ∃ i ≤ k, 2 * run x i < x) :
    r < s + (k-t) := by
  obtain ⟨i, hi, small⟩ := drop
  have low := (floor a).1
  obtain ⟨p, _, _, hs, hit, _⟩ := a
  obtain ⟨_, _, lt, _, _, guard⟩ := b
  have ti : t ≤ i := by
    apply Nat.le_of_not_gt
    intro h
    exact p (run x i) (run_pos x i (by omega)) (by omega)
      (t-i) (by omega) (by rw [← run_add, Nat.add_sub_of_le (by omega : i ≤ t)])
  apply Nat.lt_of_not_ge
  intro longer
  have bad := guard (s+(i-t)) (by omega) (by omega)
  rw [run_add, hit, ← run_add, Nat.add_sub_of_le ti] at bad
  omega

theorem unique {x y t k w s : Nat} (ht : t ≤ k) (a : Arrival x t k w s)
    (b : Arrival y t k w s) : x = y := by
  have e := a.2.2.2.2.1.symm.trans b.2.2.2.2.1
  have u := a.2.2.1
  have v := b.2.2.1
  rcases Nat.lt_trichotomy x y with h | h | h
  · exact False.elim (b.1 x (by omega) h t ht e)
  · exact h
  · exact False.elim (a.1 y (by omega) h t ht e.symm)

end Collatz.VisitorClock
