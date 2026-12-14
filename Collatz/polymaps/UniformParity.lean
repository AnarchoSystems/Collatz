/-
Uniform comparison of parity observations for an arbitrary map and
a shortcut T. The length counts the starting parity at time zero.
-/
namespace Collatz.Polymaps.UniformParity

def step (c x : Nat) := ite (x % 2 = 0) (x/2) (3*(x/2)+c)

def agrees (f g : Nat → Nat) (x y k : Nat) :=
  ∀ j, j < k → Nat.repeat f j x % 2 = Nat.repeat g j y % 2

def uniform (g : Nat → Nat) (c k : Nat) :=
  ∀ x, agrees g (step c) x x k

def low (g : Nat → Nat) (c k : Nat) :=
  ∀ x, g x % 2^k = step c x % 2^k

private theorem split_bits (x y k : Nat) :
    Iff (x % 2^(k+1) = y % 2^(k+1))
      (x % 2 = y % 2 ∧ x / 2 % 2^k = y / 2 % 2^k) := by
  rw [Nat.pow_succ', Nat.mod_mul, Nat.mod_mul (x := y)]
  omega

private theorem triple (x y c k : Nat) :
    Iff ((3*x+c) % 2^k = (3*y+c) % 2^k) (x % 2^k = y % 2^k) := by
  induction k generalizing x y c with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [split_bits, split_bits x y k]
    have hx : (3*x+c)/2 = 3*(x/2)+(3*(x%2)+c)/2 := by omega
    have hy : (3*y+c)/2 = 3*(y/2)+(3*(y%2)+c)/2 := by omega
    rw [hx, hy]
    by_cases h : x%2 = y%2
    · rw [h, ih]
      omega
    · omega

theorem step_bits (c x y k : Nat) :
    Iff (x % 2^(k+1) = y % 2^(k+1))
      (x % 2 = y % 2 ∧ step c x % 2^k = step c y % 2^k) := by
  rw [split_bits]
  by_cases h : x%2 = y%2
  · unfold step
    rw [h]
    by_cases he : y%2 = 0
    · simp [he]
    · simp only [ite_eq_right he, triple]
  · simp [h]

private theorem shift (f : Nat → Nat) (j x : Nat) :
    Nat.repeat f (j+1) x = Nat.repeat f j (f x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg f ih

theorem suffix (f g : Nat → Nat) (x y k : Nat) :
    Iff (agrees f g x y (k+1)) (x%2 = y%2 ∧ agrees f g (f x) (g y) k) := by
  refine ⟨fun h => ⟨h 0 (by omega), ?_⟩, ?_⟩
  · intro j hj
    have ht := h (j+1) (by omega)
    rw [shift, shift g] at ht
    exact ht
  · intro h j hj
    induction j with
    | zero => exact h.1
    | succ j ih =>
      rw [shift, shift g]
      exact h.2 j (by omega)

theorem shortcut_prefix (c x y k : Nat) :
    Iff (agrees (step c) (step c) x y k) (x % 2^k = y % 2^k) := by
  induction k generalizing x y with
  | zero => simp [agrees, Nat.mod_one]
  | succ k ih => rw [suffix, ih, step_bits]

variable {g : Nat → Nat} {c k : Nat}

/-- Once the shorter comparison holds everywhere, the one extra bit
at x tests the output residue at that very x. -/
theorem extend_at (h : uniform g c k) (x : Nat) :
    Iff (agrees g (step c) x x (k+1)) (g x % 2^k = step c x % 2^k) := by
  rw [suffix, ← shortcut_prefix c]
  refine ⟨fun a j hj => ?_, fun a => ⟨rfl, ?_⟩⟩
  · exact Eq.trans (Eq.symm (h (g x) j hj)) (a.2 j hj)
  · intro j hj
    exact Eq.trans (h (g x) j hj) (a j hj)

theorem uniform_iff (g : Nat → Nat) (c k : Nat) :
    Iff (uniform g c (k+1)) (low g c k) := by
  refine ⟨?_, ?_⟩
  · intro h x
    have hs : uniform g c k := fun y j hj => h y j (by omega)
    exact (extend_at hs x).mp (h x)
  · induction k with
    | zero =>
      intro h x
      exact (extend_at (g := g) (c := c) (k := 0)
        (fun _ _ hj => by omega) x).mpr (h x)
    | succ k ih =>
      intro h x
      have hl : low g c k := by
        intro y
        have he := h y
        rw [Nat.pow_succ] at he
        have hc := congrArg (fun z => z % 2^k) he
        change g y % (2^k * 2) % 2^k = step c y % (2^k * 2) % 2^k at hc
        rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod] at hc
        exact hc
      exact (extend_at (ih hl) x).mpr (h x)

theorem next_failure (h : low g c k) (x : Nat)
    (hx : g x % 2^(k+1) ≠ step c x % 2^(k+1)) :
    agrees g (step c) x x (k+1) ∧
    Nat.repeat g (k+1) x % 2 ≠ Nat.repeat (step c) (k+1) x % 2 := by
  have hu := (uniform_iff g c k).mpr h
  refine ⟨hu x, ?_⟩
  intro he
  apply hx
  apply (extend_at hu x).mp
  intro j hj
  by_cases ht : j = k+1
  · rw [ht]
    exact he
  · exact hu x j (by omega)

theorem all_depths (h : ∀ k, uniform g c (k+1)) : g = step c := by
  apply funext
  intro x
  have he := (uniform_iff g c (g x + step c x)).mp (h _) x
  have hm := Nat.lt_two_pow_self (n := g x + step c x)
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at he
  exact he

/-- A single starting point cannot replace the uniform hypothesis. -/
def alternate (x : Nat) := ite (x = 1) 4 1

theorem single_start :
    (∀ k, agrees alternate (step 2) 1 1 k) ∧ alternate 1 % 4 ≠ step 2 1 % 4 := by
  refine ⟨?_, by decide⟩
  intro k j hj
  have pair : ∀ i, (Nat.repeat alternate i 1 = 1 ∧ Nat.repeat (step 2) i 1 = 1) ∨
      (Nat.repeat alternate i 1 = 4 ∧ Nat.repeat (step 2) i 1 = 2) := by
    intro i
    induction i with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ i ih =>
      change (alternate (Nat.repeat alternate i 1) = 1 ∧ step 2 (Nat.repeat (step 2) i 1) = 1) ∨
        (alternate (Nat.repeat alternate i 1) = 4 ∧ step 2 (Nat.repeat (step 2) i 1) = 2)
      apply Or.elim ih
      · intro h
        rw [h.1, h.2]
        exact Or.inr ⟨rfl, rfl⟩
      · intro h
        rw [h.1, h.2]
        exact Or.inl ⟨rfl, rfl⟩
  have hp := pair j
  omega

end Collatz.Polymaps.UniformParity
