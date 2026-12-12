import Std

/-! A specialization of the p-adic Subspace Theorem and elimination
of its exceptional hyperplanes. All exponents and coefficients vary.
No external theorem is postulated as a Lean axiom. -/
namespace Collatz.Sparse

structure Term where
  c : Int
  u : Nat
  j : Nat

def Term.value (x : Term) : Int := x.u * (3:Int)^x.j
def sum (xs : List Term) := (xs.map fun x => x.c*x.value).sum

def Size (K t b : Nat) (xs : List Term) :=
  (∀ x ∈ xs, x.c ≠ 0 ∧ x.c.natAbs ≤ K ∧ 0 < x.u ∧ x.u ≤ 2^b ∧ x.j ≤ t) ∧
  ∀ x ∈ xs.tail, ∃ i : Nat, x.u = 2^i

abbrev Row := Term × Int

def equation (ys : List Row) := (ys.map fun y => y.2*y.1.value).sum

/-- Finitely many exceptional rational hyperplanes, encoded by one
bound on their primitive integral coefficients. See SUBSPACE.md. -/
def Subspace : Prop :=
  ∀ n K q : Nat, 0<q → ∃ B : Nat, ∀ t b k : Nat, ∀ xs : List Term,
    xs.length ≤ n → Size K t b xs → b ≤ t → k ≤ t →
    sum xs ≠ 0 → (2:Int)^k ∣ sum xs → q*k > q*b + 4*t+B →
    ∃ ys : List Row, ys.map Prod.fst = xs ∧ equation ys = 0 ∧
      (∀ y ∈ ys, y.2.natAbs ≤ B) ∧ (∃ y ∈ ys, y.2 ≠ 0)

def changeRow (p y : Row) : Term :=
  { y.1 with c := p.2*y.1.c - p.1.c*y.2 }

theorem combine (p : Row) (ys : List Row) :
    sum (ys.map (changeRow p)) = p.2*sum (ys.map Prod.fst) - p.1.c*equation ys := by
  induction ys with
  | nil => simp [sum,equation]
  | cons y ys ih =>
    simp only [sum,equation,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    have h : (changeRow p y).value = y.1.value := rfl
    rw [h]
    simp only [changeRow,Int.sub_mul,Int.mul_add,Int.mul_assoc]
    omega

def clean (xs : List Term) := xs.filter (fun x => decide (x.c ≠ 0))

theorem clean_sum (xs : List Term) : sum (clean xs)=sum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.c=0 <;> simp [clean,sum,h] at ih ⊢ <;> omega

theorem shrink {K t b B : Nat} {xs : List Term} {ys : List Row}
    (size : Size K t b xs) (orig : ys.map Prod.fst = xs)
    (bound : ∀ y ∈ ys, y.2.natAbs ≤ B) (p : Row) (mem : p ∈ ys) :
    let zs := clean (ys.map (changeRow p))
    zs.length < xs.length ∧ Size (B*K+K*B) t b zs := by
  subst xs
  intro zs
  have sm (y : Row) (h : y ∈ ys) := size.1 _ (List.mem_map_of_mem h)
  have cut : zs.Sublist (ys.map (changeRow p)) := List.filter_sublist
  constructor
  · have l : zs.length < (ys.map (changeRow p)).length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨changeRow p p,List.mem_map_of_mem mem,by simp [changeRow,Int.mul_comm]⟩
    simpa using l
  constructor
  · intro x h
    obtain ⟨m,e⟩ := List.mem_filter.mp h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,u,v,w,r⟩ := sm y hy
    refine ⟨of_decide_eq_true e,?_,v,w,r⟩
    unfold changeRow
    apply Nat.le_trans (Int.natAbs_sub_le ..)
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul (bound p mem) u)
      (Nat.mul_le_mul (sm p mem).2.1 (bound y hy))
  · intro x h
    have e := cut.tail.subset h
    rw [← List.map_tail] at e
    obtain ⟨y,q,rfl⟩ := List.mem_map.mp e
    exact size.2 y.1 (by rw [← List.map_tail]; exact List.mem_map_of_mem q)

theorem sparse (st : Subspace) (n K q : Nat) (pq : 0<q) :
    ∃ B : Nat, ∀ t b k : Nat, ∀ xs : List Term,
      xs.length ≤ n → Size K t b xs → b ≤ t → k ≤ t →
      sum xs ≠ 0 → (2:Int)^k ∣ sum xs → q*k ≤ q*b+4*t+B := by
  induction n generalizing K with
  | zero =>
    refine ⟨0,fun _ _ _ xs l _ _ _ ne => ?_⟩
    have : xs=[] := by simpa using l
    exact False.elim (ne (by subst xs; rfl))
  | succ n ih =>
    obtain ⟨B,h⟩ := st (n+1) K q pq
    obtain ⟨A,u⟩ := ih (B*K+K*B)
    refine ⟨B+A,fun t b k xs l s bt kt ne div => ?_⟩
    by_cases small : q*k ≤ q*b+4*t+B
    · omega
    obtain ⟨ys,e,z,w,p,m,nonzero⟩ := h t b k xs l s bt kt ne div (by omega)
    obtain ⟨short,size⟩ := shrink s e w p m
    have eq := clean_sum (ys.map (changeRow p))
    rw [combine,e,z,Int.mul_zero,Int.sub_zero] at eq
    have := u t b k _ (by omega : (clean (ys.map (changeRow p))).length ≤ n)
      size bt kt (by rw [eq]; exact Int.mul_ne_zero nonzero ne)
        (by rw [eq]; exact Int.dvd_mul_of_dvd_right div)
    omega

end Collatz.Sparse
