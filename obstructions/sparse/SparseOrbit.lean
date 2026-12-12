import obstructions.sparse.Sparse
import obstructions.sparse.Diophantine
import Collatz.Core
import Collatz.Mirror

namespace Collatz.Sparse

/-- Count the steps with nonzero affine correction. -/
inductive Path (K x : Nat) : Nat → Nat → Nat → Prop where
  | start : Path K x 0 x 0
  | more {k y d z p : Nat} {c : Int} (prev : Path K x k y d)
      (positive : 0<z) (bit : p≤1) (bound : c.natAbs≤K)
      (step : 2*(z:Int)=3^p*(y:Int)+c) :
      Path K x (k+1) z (d+if c=0 then 0 else 1)

def bump (p : Nat) (x : Term) := {x with j:=x.j+p}

theorem shift (p : Nat) (xs : List Term) :
    sum (xs.map (bump p))=3^p*sum xs := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih =>
    simp only [sum,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,Int.mul_add]
    unfold bump Term.value
    simp only [Int.pow_add]
    ac_rfl

theorem bump_size {K k b p : Nat} {xs : List Term} (s : Size K k b xs)
    (l : p≤1) : Size K (k+1) b (xs.map (bump p)) := by
  constructor
  · intro x h
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,c,d,e,f⟩ := s.1 y m
    exact ⟨a,c,d,e,by unfold bump; dsimp; omega⟩
  · intro x h
    rw [← List.map_tail] at h
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp h
    exact s.2 y m

theorem append_size {K k b : Nat} {xs : List Term} (s : Size K (k+1) b xs)
    {c : Int} (ne : c ≠ 0) (l : c.natAbs≤K) :
    Size K (k+1) (max b k) (xs ++ [⟨c,2^k,0⟩]) := by
  constructor
  · intro x h
    rcases List.mem_append.mp h with m|m
    · obtain ⟨a,d,e,f,g⟩ := s.1 x m
      exact ⟨a,d,e,Nat.le_trans f (Nat.pow_le_pow_right (by decide) (by omega)),g⟩
    obtain rfl := List.mem_singleton.mp m
    exact ⟨ne,l,Nat.pow_pos (by decide),Nat.pow_le_pow_right (by decide)
      (Nat.le_max_right ..),Nat.zero_le _⟩
  · intro x h
    rw [List.tail_append] at h
    split at h
    · simp at h
    rcases List.mem_append.mp h with m|m
    · exact s.2 _ m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨k,rfl⟩

def Estimate (K D q B : Nat) :=
  ∀ t b k : Nat, ∀ xs : List Term, xs.length ≤ D+1 → Size K t b xs →
    b≤t → k≤t → sum xs ≠ 0 → (2:Int)^k ∣ sum xs → q*k ≤ q*b+4*t+B

theorem Path.positive {K x k y d : Nat} (h : Path K x k y d) (px : 0<x) : 0<y := by
  cases h with
  | start => exact px
  | more _ pos _ _ _ => exact pos

theorem use_estimate {K D q B k t b y : Nat} {xs : List Term}
    (est : Estimate K D q B) (py : 0<y) (u : k≤t) (l : b≤t)
    (n : xs.length ≤ D+1) (s : Size K k b xs)
    (e : sum xs=2^k*(y:Int)) : q*k ≤ q*b+4*t+B := by
  apply est t b k xs n _ l u
  · rw [e]
    have := Int.mul_pos (Int.pow_pos (by decide : (0:Int)<2) (m:=k)) (show (0:Int)<y by omega)
    omega
  · rw [e]; exact ⟨_,rfl⟩
  refine ⟨fun z m => ?_,s.2⟩
  obtain ⟨a,c,d,f,g⟩ := s.1 z m
  exact ⟨a,c,d,f,by omega⟩

theorem expand {K D q B x k t y d h : Nat} (est : Estimate K D q B)
    (pk : 0<K) (px : 0<x) (small : x≤2^h) (ht : h≤t)
    (path : Path K x k y d) (nd : d≤D) (kt : k≤t) :
    ∃ b xs, b≤t ∧ q*b ≤ q*h+d*(4*t+B) ∧ List.length xs ≤ d+1 ∧
      Size K k b xs ∧ sum xs = (2:Int)^k*y := by
  induction path with
  | start =>
    refine ⟨h,[⟨1,x,0⟩],ht,by simp,by simp,⟨?_,by simp⟩,by simp [sum,Term.value]⟩
    intro w m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨by simp,pk,px,small,by simp⟩
  | @more k y d z p c path pos bit limit eq ih =>
    obtain ⟨b,xs,bt,budget,len,s,e⟩ := ih (by omega) (by omega)
    have f : (2:Int)^(k+1)*z = sum (xs.map (bump p)) + 2^k*c := by
      rw [shift,e,Int.pow_succ,Int.mul_assoc,eq,Int.mul_add,Int.mul_left_comm ((2:Int)^k)]
    by_cases zero : c=0
    · subst c
      simp only [Int.mul_zero,Int.add_zero] at f
      exact ⟨b,_,bt,by simpa using budget,by simpa using len,bump_size s bit,f.symm⟩
    have r := use_estimate est (path.positive px) (by omega : k ≤ t) bt (by omega) s e
    rw [ite_eq_right zero]
    refine ⟨max b k,_,by omega,?_,?_,append_size (bump_size s bit) zero limit,?_⟩
    · rw [Nat.succ_mul]
      rcases Nat.le_total b k with a|a
      · rw [Nat.max_eq_right a]; omega
      rw [Nat.max_eq_left a]; omega
    · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]; omega
    · rw [f]
      simp [sum,List.sum_append,Term.value,Int.mul_comm c]

/-- After h input bits, even an arbitrarily small fixed fractional
extension requires an unbounded number of nonzero corrections. -/
theorem beyond (st : Subspace) (K D r : Nat) (pk : 0<K) :
    ∃ B : Nat, ∀ x h t y d, 0<x → x≤2^h → Path K x t y d → d≤D →
      r*t ≤ (r+1)*h+B := by
  let q := (D+1)*(4*(r+1))
  have pq : 0<q := Nat.mul_pos (by omega) (Nat.mul_pos (by decide) (by omega))
  obtain ⟨B,est⟩ := sparse st (D+1) K q pq
  refine ⟨B,fun x h t y d px small path nd => ?_⟩
  by_cases ht : h≤t
  · obtain ⟨b,xs,bt,budget,len,s,e⟩ := expand est pk px small ht path nd (Nat.le_refl t)
    have f := use_estimate est (path.positive px) (Nat.le_refl t) bt (by omega) s e
    have g : q*t ≤ q*h+(D+1)*(4*t+B) := by
      have := Nat.mul_le_mul_right (4*t+B) nd
      rw [Nat.succ_mul D]; omega
    unfold q at g
    rw [Nat.mul_assoc,Nat.mul_assoc (D+1),← Nat.mul_add] at g
    have l := Nat.le_of_mul_le_mul_left g (by omega)
    rw [Nat.mul_assoc,Nat.mul_assoc 4,Nat.succ_mul r t] at l
    omega
  have := Nat.mul_le_mul_left r (show t≤h by omega)
  rw [Nat.succ_mul]; omega

/-- A reference can change arbitrarily. Charge for the parity disagreements
and for resetting it instead of following the minus map. -/
def errors (orbit ref : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t+1 => errors orbit ref t +
      if orbit t%2=ref t%2 ∧ ref (t+1)=Mirror.step (ref t) then 0 else 1

def defect (x u v : Nat) : Int :=
  2*((step x + v : Nat) : Int) - 3^(x%2)*((x+u : Nat) : Int)

theorem local_step {x u v M : Nat} (a : u≤M) (b : v≤M) :
    (defect x u v).natAbs ≤ 3*M+1 ∧
    (x%2=u%2 ∧ v=Mirror.step u → defect x u v=0) := by
  unfold defect step Mirror.step
  by_cases h : x%2=0
  · rw [h,Int.pow_zero]; simp; split <;> omega
  rw [show x%2=1 by omega,Int.pow_one]
  simp; split <;> omega

theorem track (x t M : Nat) (ref : Nat → Nat) (px : 0<x) (b : ∀ i, ref i≤M) :
    ∃ d, d ≤ errors (run x) ref t ∧
      Path (3*M+1) (x+ref 0) t (run x t+ref t) d := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,.start⟩
  | succ t ih =>
    obtain ⟨d,l,path⟩ := ih
    obtain ⟨cap,agree⟩ := local_step (x:=run x t) (b t) (b (t+1))
    have v : run x (t+1)=step (run x t) := by rw [run_add]; rfl
    have pos := run_pos x (t+1) px
    have eq : 2*((run x (t+1)+ref (t+1) : Nat) : Int) =
        3^(run x t%2)*((run x t+ref t : Nat) : Int)+defect (run x t) (ref t) (ref (t+1)) := by
      unfold defect; rw [v]; omega
    refine ⟨_,?_,.more path (by omega) (by omega) cap eq⟩
    rw [errors]
    split <;> split <;> first | omega | exact False.elim (by apply_assumption; exact agree (by assumption))

theorem shadowing (st : Subspace) (M D r : Nat) :
    ∃ B : Nat, ∀ x h t ref, 0<x → x+ref 0≤2^h → (∀ i, ref i≤M) →
      errors (run x) ref t ≤ D → r*t ≤ (r+1)*h+B := by
  obtain ⟨B,f⟩ := beyond st (3*M+1) D r (by omega)
  refine ⟨B,fun x h t ref px hx b cost => ?_⟩
  obtain ⟨d,l,g⟩ := track x t M ref px b
  exact f _ _ _ _ _ (by omega) hx g (by omega)

def turns (x : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => turns x t + if run x t%2=run x (t+1)%2 then 0 else 1

theorem turn_count (x t : Nat) :
    errors (run x) (fun i => run x i%2) t = turns x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [errors,turns,ih]
    have s : Mirror.step (run x t%2) = run x t%2 := by unfold Mirror.step; split <;> omega
    rw [s]
    split <;> split <;> omega

/-- All the changes of parity are counted together. There is only
one cofactor on the right, no matter how many rises we allow. -/
theorem rises (st : Subspace) (D r : Nat) :
    ∃ B : Nat, ∀ n a m h T, 0<n → n+1=2^a*m → m≤2^h →
      turns n (a+T) ≤ D → r*T ≤ a+(r+1)*h+B := by
  obtain ⟨B,f⟩ := shadowing st 1 D r
  refine ⟨B,fun n a m h T p e l cost => ?_⟩
  have sm : n + run n 0%2 ≤ 2^(a+h) := by
    rw [Nat.pow_add]
    exact Nat.le_trans (by omega : n + run n 0%2 ≤ 2^a*m) (Nat.mul_le_mul_left _ l)
  have := f n (a+h) (a+T) (fun i => run n i%2) p sm (fun i => by omega) (by rwa [turn_count])
  rw [Nat.mul_add,Nat.mul_add (r+1),Nat.succ_mul r a] at this
  omega

theorem follows (s i : Nat) : Mirror.run s (i+1)=Mirror.step (Mirror.run s i) := by
  rw [Mirror.run_add]; rfl

theorem exact_match (f : Nat → Nat) (s t : Nat)
    (h : ∀ i, i<t → f i%2=Mirror.run s i%2) :
    errors f (Mirror.run s) t=0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [errors,ih (fun i l => h i (by omega)),ite_eq_left ⟨h t (by omega),follows ..⟩]

theorem five (st : Subspace) (D r : Nat) :
    ∃ B : Nat, ∀ x h t, 0<x → x+5≤2^h →
      errors (run x) (Mirror.run 5) t ≤ D → r*t ≤ (r+1)*h+B := by
  obtain ⟨B,u⟩ := shadowing st 10 D r
  exact ⟨B,fun x h t p l => u x h t (Mirror.run 5) p l
    (fun i => by have := Mirror.orbit_5 i; omega)⟩

theorem mirror_fails (D r B : Nat) (p : 0<r) :
    ∃ t, errors (Mirror.run 5) (Mirror.run 5) t ≤ D ∧ (r+1)*4+B < r*t := by
  refine ⟨(r+1)*4+B+1,?_,?_⟩
  · rw [exact_match _ _ _ (by intros; rfl)]; omega
  · exact Nat.le_mul_of_pos_left _ p

theorem sharp (h : Nat) (p : 3≤h) :
    ∃ x, 0<x ∧ x+5=2^h ∧ errors (run x) (Mirror.run 5) h = 0 := by
  have a : 8 ≤ 2^h := Nat.pow_le_pow_right (by decide : 0<2) p
  have e : 2^h-5+5=2^h := by omega
  exact ⟨_,by omega,e,exact_match _ _ _ ((Diophantine.match_iff ..).mpr (by rw [e]; exact Nat.dvd_refl _))⟩

end Collatz.Sparse
