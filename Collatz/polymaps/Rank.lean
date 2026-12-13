import Collatz.polymaps.OnePrime

/-! A rank certificate for residue programs. -/
namespace Collatz.Polymaps.Rank
open OnePrime

/-- An increase past K locks the program into strictly increasing rank.
The rank need not be injective. -/
structure Certificate (T r : Nat → Nat) (K : Nat) : Prop where
  dominates : ∀ x, x ≤ r x
  locks : ∀ x, K < r (T x) → r x < r (T x) → r (T x) < r (T (T x))

variable {T r : Nat → Nat} {K x M : Nat}

private theorem onward (cert : Certificate T r K) (hk : K≤M) (hx : r x≤M) :
    ∀ n, M < r (iter T n x) → r (iter T n x) < r (iter T (n+1) x) := by
  intro n
  induction n with
  | zero => intro h; exact (Nat.not_lt_of_ge hx h).elim
  | succ n ih =>
    intro h
    have a : r (iter T n x) < r (iter T (n+1) x) := by
      by_cases e : M < r (iter T n x)
      · exact ih e
      · omega
    rw [iter_succ' T (n+1),iter_succ']
    rw [iter_succ'] at a h
    exact cert.locks _ (by omega) a

private theorem later (cert : Certificate T r K) (hk : K≤M) (hx : r x≤M)
    {n : Nat} (high : M < r (iter T n x)) (d : Nat) :
    r (iter T n x) + d ≤ r (iter T (n+d) x) := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have := onward cert hk hx (n+d) (by omega)
    rw [← Nat.add_assoc n]
    omega

/-- Stop scanning as soon as the rank crosses M. -/
def bounded (T r : Nat → Nat) (M x : Nat) : Bool :=
  (List.range (M+2)).all fun i => decide (r (iter T i x) ≤ M)

private theorem repeated (dom : ∀ z, z≤r z)
    (low : bounded T r M x = true) :
    ∃ i j, i<j ∧ j≤M+1 ∧ iter T i x = iter T j x := by
  simp only [bounded,List.all_eq_true,List.mem_range,decide_eq_true_eq] at low
  apply pigeon (M+1) (fun i => iter T i x)
  intro n hn
  exact Nat.lt_succ_of_le (Nat.le_trans (dom _) (low n (by omega)))

theorem periodic_correct (cert : Certificate T r K) (hk : K≤M) (hx : r x≤M) :
    bounded T r M x = true ↔ EvPeriodic T x := by
  constructor
  · intro h
    obtain ⟨i,j,l,_,e⟩ := repeated cert.dominates h
    exact ⟨i,j-i,by omega,by rw [Nat.add_sub_of_le (by omega : i≤j),e]⟩
  · rintro ⟨t,P,p,e⟩
    simp only [bounded,List.all_eq_true,List.mem_range,decide_eq_true_eq]
    intro n _
    apply Nat.le_of_not_gt
    intro high
    have h := later cert hk hx high t
    have f := later cert hk hx (n:=n+t) (by omega) P
    rw [show n+t+P=t+P+n by omega,iter_add T (t+P),e,← iter_add,Nat.add_comm t n] at f
    omega

/-- Test the target before each transition and stop at rank overflow. -/
def scan (T r : Nat → Nat) (M y : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, x => if M < r x then false else (x == y || scan T r M y n (T x))

private theorem scan_spec (n y : Nat) :
    scan T r M y n x = true ↔
    ∃ i<n, iter T i x = y ∧ ∀ j≤i, r (iter T j x) ≤ M := by
  induction n generalizing x with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan]
    split
    · rename_i high
      constructor
      · intro h; contradiction
      · rintro ⟨i,_,_,h⟩
        exact (Nat.not_lt_of_ge (h 0 (Nat.zero_le _)) high).elim
    · rename_i low
      rw [Bool.or_eq_true,beq_iff_eq,ih]
      constructor
      · rintro (e|⟨i,l,e,h⟩)
        · exact ⟨0,by omega,e,fun j hj => by
            rw [show j=0 by omega,iter]; omega⟩
        · refine ⟨i+1,by omega,e,?_⟩
          rintro (_|j) hj
          · exact Nat.le_of_not_gt low
          · exact h j (by omega)
      · rintro ⟨_|i,l,e,h⟩
        · exact .inl e
        · exact .inr ⟨i,by omega,e,fun j hj => h (j+1) (by omega)⟩

def hits (T r : Nat → Nat) (M x y : Nat) : Bool := scan T r M y (M+2) x

/-- A bound on prefixes of successful searches is enough. -/
theorem reach_of_prefix {y : Nat} (dom : ∀ z, z≤r z)
    (prefixBound : ∀ n, iter T n x=y → ∀ i≤n, r (iter T i x) ≤ M) :
    hits T r M x y = true ↔ Reaches T x y := by
  rw [hits,scan_spec]
  constructor
  · rintro ⟨i,_,e,_⟩
    exact ⟨i,e⟩
  · rintro ⟨n,e⟩
    induction n using Nat.strongRecOn with
    | ind n ih =>
      have safe := prefixBound n e
      by_cases short : n<M+2
      · exact ⟨n,short,e,safe⟩
      have low : bounded T r M x = true := by
        simp only [bounded,List.all_eq_true,List.mem_range,decide_eq_true_eq]
        exact fun i l => safe i (by omega)
      obtain ⟨i,j,l,b,eq⟩ := repeated dom low
      apply ih (i+(n-j)) (by omega)
      rw [iter_add,eq,← iter_add,Nat.add_sub_of_le (by omega : j≤n),e]

theorem reach_correct (cert : Certificate T r K) (hk : K≤M) (hx : r x≤M)
    {y : Nat} (hy : r y≤M) : hits T r M x y = true ↔ Reaches T x y := by
  apply reach_of_prefix cert.dominates
  intro n e i l
  apply Nat.le_of_not_gt
  intro high
  have h := later cert hk hx high (n-i)
  rw [Nat.add_sub_of_le l,e] at h
  omega

/-- For at most d trailing zeroes, assign weight 3^(d-v₂(x)).
Outside this range use weight one. -/
def weight : Nat → Nat → Nat
  | 0, _ => 1
  | d+1, x => if x%2=0 then weight d (x/2) else 3^(d+1)

def rank (d x : Nat) := weight d x * x

private theorem dominates (d x : Nat) : x≤rank d x := by
  apply Nat.le_mul_of_pos_left
  induction d generalizing x with
  | zero => exact Nat.zero_lt_one
  | succ d ih =>
    rw [weight]
    split
    · exact ih _
    · exact Nat.pow_pos (by decide)

private theorem div_half {d x : Nat} (e : x%2=0) :
    2^(d+1) ∣ x ↔ 2^d ∣ x/2 := by
  rw [Nat.pow_succ',show x=2*(x/2) from by omega] -- also rewrites the right side
  rw [Nat.mul_div_cancel_left _ (by decide)]
  exact Nat.mul_dvd_mul_iff_left (by decide)

private theorem outside {d x : Nat} (h : 2^d ∣ x) : weight d x=1 := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    have e := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans
      (show 2 ∣ 2^(d+1) by rw [Nat.pow_succ']; exact Nat.dvd_mul_right ..) h)
    rw [weight,ite_eq_left e]
    exact ih ((div_half e).mp h)

private theorem ratio {d x : Nat} (h : ¬2^(d+1) ∣ x) :
    weight (d+1) x=3*weight d x := by
  induction d generalizing x with
  | zero =>
    have o : x%2≠0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
    simp [weight,o]
  | succ d ih =>
    by_cases e : x%2=0
    · rw [weight,ite_eq_left e,weight.eq_2 x d,ite_eq_left e]
      exact ih (fun a => h ((div_half e).mpr a))
    · rw [weight,ite_eq_right e,weight.eq_2 x d,ite_eq_right e,Nat.pow_succ']

/-- If every odd output avoids zero modulo 2^(d+1), the growing
residues form a closed set. An odd input above H must expand by
more than 3^d. No monotonicity on the finite low region is needed. -/
theorem of_no_root {d H : Nat}
    (even : ∀ x, x%2=0 → T x=x/2)
    (avoid : ∀ x, x%2=1 → ¬ 2^(d+1) ∣ T x)
    (grow : ∀ x, x%2=1 → H<x → 3^d*x<T x) :
    Certificate T (rank d) (3^d*H) := by
  refine ⟨dominates d,?_⟩
  intro x high up
  have active : ¬ 2^(d+1) ∣ T x := by
    by_cases e : x%2=0
    · rw [even x e] at up ⊢
      intro h
      have m := Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : d≤d+1)) h
      have l := dominates d x
      unfold rank at up l
      rw [outside m,Nat.one_mul] at up
      omega
    · exact avoid x (by omega)
  generalize T x = y at active high ⊢
  by_cases e : y%2=0
  · rw [even y e]
    cases d with
    | zero => exact (active (Nat.dvd_of_mod_eq_zero e)).elim
    | succ d =>
      have a : ¬2^(d+1) ∣ y/2 := fun h => active ((div_half e).mpr h)
      rw [rank,weight,ite_eq_left e,rank,ratio a,Nat.mul_assoc]
      have p : 0<y := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) high)
      have g := dominates d (y/2)
      unfold rank at g
      have z : weight d (y/2)*y=2*(weight d (y/2)*(y/2)) := by
        rw [Nat.mul_left_comm 2,show 2*(y/2)=y by omega]
      omega
  · have eq : rank d y=3^d*y := by
      cases d with
      | zero => rfl
      | succ d => rw [rank,weight,ite_eq_right e]
    rw [eq] at high ⊢
    exact Nat.lt_of_lt_of_le (grow y (by omega) (Nat.lt_of_mul_lt_mul_left high)) (dominates d _)

/-- A nonmultiplicative quadratic example. -/
def square (x : Nat) := if x%2=0 then x/2 else x*x+1

theorem square_cert : Certificate square (rank 1) 9 := by
  apply of_no_root (d:=1) (H:=3)
  · intro x e; simp [square,e]
  · intro x o
    rw [square,ite_eq_right (by omega)]
    have r : x%4=1 ∨ x%4=3 := by omega
    intro h
    have m := Nat.mod_eq_zero_of_dvd h
    change (x*x+1)%4=0 at m
    rw [Nat.add_mod,Nat.mul_mod] at m
    rcases r with r|r <;> rw [r] at m <;> contradiction
  · intro x o l
    rw [square,ite_eq_right (by omega)]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (by omega))

example : bounded square (rank 1) 9 1 = true := by decide
example : bounded square (rank 1) 9 3 = false := by decide
example : hits square (rank 1) 15 3 5 = true := by decide
example : hits square (rank 1) 21 3 7 = false := by decide

end Collatz.Polymaps.Rank
