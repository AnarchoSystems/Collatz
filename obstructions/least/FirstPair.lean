import obstructions.least.Gaps

namespace Collatz.Gaps
open Progressions

def Bad (n : Nat) := 0 < n ∧ ¬ ReachesOne n
def Pair (X : Nat) := Bad (X-2) ∧ Bad (X-1)
def First (X : Nat) := Pair X ∧ ∀ Y < X, ¬ Pair Y

theorem Bad.runBad {n : Nat} (h : Bad n) (t : Nat) : Bad (run n t) :=
  ⟨run_pos _ _ h.1,fun e => h.2 (rewind _ _ e)⟩

theorem Bad.back {n m t : Nat} (h : Bad n) (p : 0 < m) (e : run m t = n) : Bad m :=
  ⟨p,fun w => h.2 (e ▸ forward _ t w)⟩

theorem Bad.large {n : Nat} (h : Bad n) : 65536 ≤ n :=
  Nat.le_of_not_gt (fun e => h.2 (descentOK_sound _ _ small_65536 n h.1 e))

-- Both 8j+4 and 8j+5 reach 3j+2 after three shortcut steps.
theorem twins (j : Nat) (h : Bad (3*j+2)) : Pair (8*j+6) := by
  constructor
  · apply h.back (by omega) (t:=3)
    rw [show 8*j+6-2 = 4+2^3*j by omega,affine]
    change 2+3*j = _
    omega
  · apply h.back (by omega) (t:=3)
    rw [show 8*j+6-1 = 5+2^3*j by omega,affine]
    change 2+3*j = _
    omega

theorem Bad.near {n : Nat} (h : Bad n) : ∃ X, Pair X ∧ X ≤ 4*n+2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have := h.large
    by_cases e : n%2 = 0
    · have r : step n = n/2 := by unfold step; split <;> omega
      obtain ⟨X,p,w⟩ := ih (step n) (by omega) (h.runBad 1)
      exact ⟨X,p,by omega⟩
    have q := odd_step n (by omega)
    have g : 3*(n/2)+2 = step n := by omega
    exact ⟨_,twins (n/2) (g.symm ▸ h.runBad 1),by omega⟩

theorem first_exists (no : ¬ Conjecture) : ∃ X, First X := by
  have one : ∃ n, Bad n := by
    apply Classical.byContradiction
    intro f
    exact no (fun n p => Classical.byContradiction (fun h => f ⟨n,p,h⟩))
  obtain ⟨n,b⟩ := one
  obtain ⟨X,p,w⟩ := b.near
  clear w b n
  induction X using Nat.strongRecOn with
  | ind X ih =>
    by_cases h : ∃ Y < X, Pair Y
    · obtain ⟨Y,l,q⟩ := h
      exact ih Y l q
    exact ⟨X,p,fun Y l q => h ⟨Y,l,q⟩⟩

variable {X : Nat}

theorem First.floor (f : First X) {n : Nat} (b : Bad n) : X ≤ 4*n+2 := by
  obtain ⟨Y,p,w⟩ := b.near
  have : X ≤ Y := Nat.le_of_not_gt (fun l => f.2 Y l p)
  omega

theorem First.no_descent (f : First X) (K B : Nat) : ¬ CanDescend X K B := by
  rintro ⟨y,pos,l,h⟩
  have g (i : Nat) (hi : i ≤ 1) : Bad (y+i) := by
    obtain ⟨s,t,_,_,e⟩ := h i hi
    rcases e with e|e
    · exact (f.1.1.runBad t).back (by omega) e
    · exact (f.1.2.runBad t).back (by omega) e
  apply f.2 (y+2) l
  exact ⟨g 0 (by decide),g 1 (by decide)⟩

theorem First.residue (f : First X) :
    X%6 ≠ 0 ∧ X%72 ≠ 64 := by
  have := f.1.1.large
  constructor
  · intro e
    exact f.no_descent 1 2 ((two_extra_iff (by change 2 ∣ X; omega)
      (by omega) (by decide)).mpr (by omega))
  · intro e
    exact f.no_descent 3 3 (three_extra (by change 8 ∣ X; omega)
      (by omega) (by decide) (by omega))

theorem First.quadruple (f : First X) {n : Nat} (e : X = 4*n+2) :
    Bad n ∧ (∀ j < n, ¬ Bad j) ∧ n%2 = 1 ∧ n%3 = 0 := by
  have b : Bad n := by
    have r : run (X-2) 2 = n := by
      simp only [run,step]; split <;> split <;> omega
    exact r ▸ f.1.1.runBad 2
  have l := b.large
  have first (j : Nat) (lt : j < n) (w : Bad j) : False := by
    have := f.floor w
    omega
  have odd : n%2 = 1 := by
    by_cases h : n%2 = 0
    · have r : step n = n/2 := by unfold step; split <;> omega
      exact (first (step n) (by omega) (b.runBad 1)).elim
    omega
  refine ⟨b,first,odd,?_⟩
  have := f.residue.1
  by_cases u : n%3 = 2
  · have g : 3*(n/3)+2 = n := by omega
    exact (f.2 _ (by omega : 8*(n/3)+6 < X) (twins _ (g.symm ▸ b))).elim
  omega

-- The first bad pair cannot have either trajectory dip below one
-- quarter of its starting position.
def Candidate (X : Nat) := 65538 ≤ X ∧ X%6 ≠ 0 ∧ X%72 ≠ 64 ∧ (X%4 = 2 → X%24 = 14)
def Drop (X t : Nat) := 4*run (X-2) t+2 < X ∨ 4*run (X-1) t+2 < X

theorem quarter_iff : Conjecture ↔ ∀ X, Candidate X → ∃ t, Drop X t := by
  constructor
  · intro yes X h
    obtain ⟨t,e⟩ := hits _ (yes (X-2) (by have := h.1; omega))
    exact ⟨t,.inl (by rw [e]; have := h.1; omega)⟩
  intro test
  apply Classical.byContradiction
  intro no
  obtain ⟨X,f⟩ := first_exists no
  have := f.1.1.large
  have extra (h : X%4 = 2) : X%24 = 14 := by
    obtain ⟨_,_,a,b⟩ := f.quadruple (by omega : X = 4*(X/4)+2)
    omega
  obtain ⟨t,e⟩ := test X ⟨by omega,f.residue.1,f.residue.2,extra⟩
  exact e.elim (Nat.not_lt_of_ge (f.floor (f.1.1.runBad t)))
    (Nat.not_lt_of_ge (f.floor (f.1.2.runBad t)))

theorem climb_floor {n k : Nat} (p : 0 < n) (i : Nat) (l : i ≤ k) :
    2^k*n-1 ≤ run (2^k*n-1) i := by
  have q := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2) (n:=k)) p
  have e := rise (Nat.dvd_mul_right (2^k) n) q i l
  have s := Nat.mul_le_mul_right (2^k*n) (Nat.pow_le_pow_left (by decide : 2 ≤ 3) i)
  have := Nat.le_of_mul_le_mul_left (Nat.le_trans s (Nat.le_of_eq e.symm))
    (Nat.pow_pos (by decide : 0 < 2))
  omega

theorem no_uniform_quarter (T B : Nat) :
    ∃ X ≥ B, Candidate X ∧ ∀ t ≤ T, ¬ Drop X t := by
  have ex : ∃ m q : Nat, q = 2^T*m ∧ 0 < m ∧ q%3 = 2 ∧ B+65538 ≤ q := by
    let r := 3*(B+65538)+2
    have big : B+65538 ≤ r := by unfold r; omega
    have p : 0 < r := by omega
    have g : r%3 = 2 := by unfold r; omega
    refine ⟨2^T*r,_,rfl,Nat.mul_pos (Nat.pow_pos (by decide)) p,?_,
      Nat.le_trans big (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
        (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))⟩
    rw [← Nat.mul_assoc,← Nat.mul_pow]
    have w : (2*2)^T%3 = 1 := by
      induction T with
      | zero => rfl
      | succ t ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
    rw [Nat.mul_mod,w,g]
  obtain ⟨m,q,eq,pos,d,g⟩ := ex
  refine ⟨8*q-2,by omega,⟨by omega,by omega,by omega,by omega⟩,fun t ht => ?_⟩
  have a : run (8*q-2-2) 3 = 2^T*(3*m)-1 := by
    rw [Nat.mul_left_comm (2^T) 3,← eq]
    change run (8*q-2-2) 3 = 3*q-1
    simp only [run,step]
    split <;> split <;> split <;> omega
  have b : run (8*q-2-1) 3 = 2^T*(3*m)-1 := by
    rw [Nat.mul_left_comm (2^T) 3,← eq]
    change run (8*q-2-1) 3 = 3*q-1
    simp only [run,step]
    split <;> split <;> split <;> omega
  unfold Drop
  match t with
  | 0 => simp only [run]; omega
  | 1 => simp only [run,step]; split <;> split <;> omega
  | 2 => simp only [run,step]; repeat' first | omega | split
  | j+3 =>
    rw [Nat.add_comm j,run_add,run_add (8*q-2-1),a,b]
    have w := climb_floor (n:=3*m) (k:=T) (by omega) j (by omega)
    have e : 2^T*(3*m) = 3*q := by rw [Nat.mul_left_comm,← eq]
    omega

end Collatz.Gaps
