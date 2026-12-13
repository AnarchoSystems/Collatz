import Collatz.Centered

namespace Collatz.Factors

def block (x : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => x%2 :: block (step x) k

/-- At least m different length-k parity blocks along one trajectory. -/
def Many (n k m : Nat) :=
  ∃ f : Nat → Nat, ∀ i j, i<j → j<m →
    block (run n (f i)) k ≠ block (run n (f j)) k

theorem divides {x y k : Nat} (l : x≤y) (eq : block x k=block y k) :
    2^k ∣ y-x := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    simp only [block,List.cons.injEq] at eq
    have d : 2^k ∣ step y-step x := ih (by unfold step; split <;> split <;> omega) eq.2
    rw [Nat.pow_succ']
    have f := Nat.mul_dvd_mul_left 2 d
    by_cases c : x%2=0
    · rwa [show y-x=2*(step y-step x) by unfold step; split <;> omega]
    have cop : (2*2^k).Coprime 3 := by
      rw [← Nat.pow_succ']
      exact (show Nat.Coprime 2 3 by decide).pow_left _
    apply cop.dvd_of_dvd_mul_left
    rwa [show 3*(y-x)=2*(step y-step x) by unfold step; split <;> omega]

theorem distinct {x y k : Nat} (u : x<2^k) (v : y<2^k) (ne : x≠y) :
    block x k≠block y k := by
  intro eq
  rcases Nat.lt_or_gt_of_ne ne with l|l
  · have := Nat.le_of_dvd (by omega : 0<y-x) (divides (Nat.le_of_lt l) eq)
    omega
  have := Nat.le_of_dvd (by omega : 0<x-y) (divides (Nat.le_of_lt l) eq.symm)
  omega

theorem forward (x t : Nat) : 2^t*(run x t+1) ≤ 3^t*(x+1) := by
  induction t generalizing x with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [run,Nat.pow_succ',Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc (3^t)]
    apply Nat.le_trans (Nat.mul_le_mul_left 2 (ih _))
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (by unfold step; split <;> omega)

theorem backward (x t : Nat) : x≤2^t*run x t := by
  induction t generalizing x with
  | zero => simp [run]
  | succ t ih =>
    rw [run,Nat.pow_succ',Nat.mul_assoc]
    exact Nat.le_trans (by unfold step; split <;> omega : x≤2*step x)
      (Nat.mul_le_mul_left 2 (ih _))

theorem ahead {x h a b : Nat} (low : x<2^h) (rate : 3^a≤2^(a+b))
    {i : Nat} (l : i≤a) : run x i < 2^(h+b) := by
  have q : 3^i≤2^(i+b) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.add_right_comm i j b,Nat.pow_add,Nat.pow_add] at rate
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2≤3) j)) rate) (Nat.two_pow_pos j)
  have f := Nat.le_trans (forward x i) (Nat.mul_le_mul q (show x+1≤2^h from low))
  rw [← Nat.pow_add,Nat.add_assoc,Nat.add_comm b h,Nat.pow_add] at f
  exact Nat.le_of_mul_le_mul_left f (Nat.two_pow_pos i)

theorem around {n T i h a b : Nat} (low : run n T < 2^h)
    (rate : 3^a≤2^(a+b)) (l : T≤i+b) (u : i≤T+a) : run n i < 2^(h+b) := by
  rcases Nat.le_total T i with m|m
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le m
    rw [run_add]; exact ahead low rate (by omega)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le m
  rw [run_add] at low
  have p := Nat.pow_le_pow_right (by decide : 0<2) (by omega : d≤b)
  rw [Nat.add_comm,Nat.pow_add]
  exact Nat.lt_of_le_of_lt (backward _ d) (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left low (Nat.two_pow_pos d)) (Nat.mul_le_mul_right _ p))

theorem initial {n h a b : Nat} (esc : Escapes n) (low : n<2^h)
    (rate : 3^a≤2^(a+b)) : Many n (h+b) (a+1) :=
  ⟨fun i => i,fun i j l u => distinct (ahead low rate (by dsimp; omega)) (ahead low rate (by dsimp; omega))
    (esc i j l)⟩

/-- A second low state at a distant time yields a disjoint second family.
Block lengths can extend well past the time of the second visit. -/
theorem revisit {n T h a b : Nat} (esc : Escapes n) (low : n<2^h)
    (rate : 3^a≤2^(a+b)) (late : a+b<T) (again : run n T<2^h) :
    Many n (h+b) (2*a+b+2) := by
  let f (i : Nat) := if i≤a then i else T-b+(i-(a+1))
  have g (i : Nat) (u : i<2*a+b+2) : run n (f i)<2^(h+b) := by
    unfold f; split
    · exact ahead low rate (by omega)
    exact around again rate (by omega) (by omega)
  refine ⟨f,fun i j l u => distinct (g i (by omega)) (g j u) (esc _ _ ?_)⟩
  unfold f; split <;> split <;> omega

theorem cycle {n t h a b : Nat} (fresh : Fresh n t) (ret : run n t=n)
    (low : n<2^h) (rate : 3^a≤2^(a+b)) :
    Many n (h+b) (min t (a+b+1)) := by
  let m := min t (a+b+1)
  let f (i : Nat) := if i≤a then i else t-m+i
  have g (i : Nat) (u : i<m) : run n (f i)<2^(h+b) := by
    unfold f; split
    · exact ahead low rate (by omega)
    have h' : run n t<2^h := by rwa [ret]
    exact around h' rate (by unfold m at *; omega) (by omega)
  refine ⟨f,fun i j l u => distinct (g i (by unfold m; omega)) (g j u)
    (fresh _ _ ?_ ?_)⟩
  · unfold f; split <;> split <;> omega
  unfold f m; split <;> omega

theorem concrete (q : Nat) : 3^(17*q)≤2^(17*q+10*q) := by
  rw [← Nat.add_mul,Nat.pow_mul,Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

/-- If all large lengths k have fewer than 4k factors, every late time
is high. The late window can start directly after the initial one. -/
theorem fast {n : Nat} (esc : Escapes n) (K : Nat)
    (few : ∀ k≥K, ¬ Many n k (4*k)) :
    ∃ B, ∀ T≥B, 2^((T-1)/27) ≤ run n T := by
  refine ⟨27*(n+K+1)+1,fun T l => ?_⟩
  let q := (T-1)/27
  let h := (T-1)/27
  have u : n<h := by unfold h; omega
  have low : n<2^h := Nat.lt_trans u (Nat.lt_two_pow_self)
  apply Nat.le_of_not_gt
  intro small
  have v := revisit esc low (concrete q) (by unfold q; omega) small
  obtain ⟨f,d⟩ := v
  exact few (h+10*q) (by unfold h q; omega) ⟨f,fun i j s r =>
    d i j s (by unfold h q at *; omega)⟩

end Collatz.Factors
