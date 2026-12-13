import Collatz.Level

namespace Collatz.Range.Level

variable {b x y q t : Nat}

/-- Predict a band change using the current band number. -/
noncomputable def err (b : Nat) (f : Nat → Bool) (x : Nat) :=
  if f (lvl b x) then 1-changeBit b x else changeBit b x

theorem err_bit (b x : Nat) (f : Nat → Bool) : err b f x≤1 := by
  unfold err changeBit
  split <;> split <;> omega

noncomputable def misses (b : Nat) (f : Nat → Bool) (x : Nat) :=
  (List.finRange 65).filter fun i => decide (err b f (run x i.val)=1)

theorem agree (f : Nat → Bool) (h : misses b f x=misses b f y) (i : Nat) (l : i<65)
    (w : lvl b (run x i)=lvl b (run y i)) :
    changeBit b (run x i)=changeBit b (run y i) := by
  have v : (⟨i,l⟩ : Fin 65)∈misses b f x ↔ ⟨i,l⟩∈misses b f y := by rw [h]
  simp only [misses,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq] at v
  change (err b f (run x i)=1 ↔ err b f (run y i)=1) at v
  unfold err at v
  rw [w] at v
  unfold changeBit at v ⊢
  split at v <;> split <;> split <;> simp_all

noncomputable def errors (b : Nat) (f : Nat → Bool) (x : Nat) : Nat → Nat
  | 0 => 0
  | q+1 => (misses b f x).length + errors b f (run x 65) q

noncomputable def code (b : Nat) (f : Nat → Bool) (x : Nat) : Nat → Nat
  | 0 => 0
  | q+1 => mark b x+2*pack (code b f (run x 65) q) (misses b f x)

theorem size (b : Nat) (f : Nat → Bool) (x q : Nat) :
    code b f x q<2^(2*q+8*errors b f x q) := by
  induction q generalizing x with
  | zero => simp [code,errors]
  | succ q ih =>
    have u := pack_lt (misses b f x) (ih (run x 65))
    have v : mark b x<2 := by unfold mark; split <;> decide
    rw [code,errors,show 2*(q+1)+8*((misses b f x).length+errors b f (run x 65) q)=
      1+(1+8*(misses b f x).length+(2*q+8*errors b f (run x 65) q)) by omega,Nat.pow_add 2 1]
    omega

theorem recover (large : 65536≤b) (f : Nat → Bool)
    (h : ∀ i, b≤run x i) (g : ∀ i, b≤run y i) (r : Near x y)
    (same : lvl b x=lvl b y) (e : code b f x q=code b f y q) :
    Factors.block x (65*q)=Factors.block y (65*q) := by
  induction q generalizing x y with
  | zero => rfl
  | succ q ih =>
    rw [code,code] at e
    have low (z : Nat) : mark b z<2 := by unfold mark; split <;> decide
    have := low x
    have := low y
    obtain ⟨a,u⟩ := unpack (s:=misses b f x) (t:=misses b f y)
      (x:=code b f (run x 65) q) (y:=code b f (run y 65) q) (by omega)
    obtain ⟨d,w⟩ := decode_block large h g r same (by omega) (agree f a)
    rw [Nat.mul_succ,Nat.add_comm]
    exact Range.join d (ih (fun i => by rw [← run_add]; exact h _)
      (fun i => by rw [← run_add]; exact g _) (r.follow d) w u)

end Collatz.Range.Level
