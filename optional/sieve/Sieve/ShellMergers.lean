import Collatz.NearBudget
import Collatz.Mirror

namespace Collatz.ShellMergers

variable {m x z t k y : Nat}

/-- A shortcut segment starting in the shell, with a floor including
the endpoint. -/
def Path (m t y x : Nat) :=
  x < 2*m ∧ Stays m x t ∧ run x t = y

private theorem floor (p : Path m t y x) : m ≤ x := p.2.1 0 (Nat.zero_le _)

private theorem squeeze (p : Path m t y x) :
    3^odds x t*x ≤ 2^t*y ∧
    (3*m-t)*(2^t*y) ≤ 3*m*(3^odds x t*x) := by
  obtain ⟨w,tr,l,c⟩ := NearBudget.actual x t
  have a := Family.affine_trace (b:=1) rfl w tr
  have b := Capacity.charge (m:=m) rfl w tr (by
    intro i h
    rw [NearBudget.one]
    exact p.2.1 i (by omega))
  rw [l,c,Nat.one_mul,p.2.2] at a
  rw [l,c,p.2.2] at b
  have h := Nat.le_trans b (Nat.mul_le_mul_right _ (odds_le x t))
  refine ⟨by omega,?_⟩
  rw [Nat.sub_mul]
  have e := Nat.mul_le_mul_left (3*m) (Nat.le_of_eq a)
  rw [Nat.mul_add] at e
  omega

private theorem band (p : Path m t y x) (short : t ≤ m) :
    3^odds x t*m ≤ 2^t*y ∧ 2^t*y < 3*(3^odds x t*m) := by
  obtain ⟨a,b⟩ := squeeze p
  refine ⟨Nat.le_trans (Nat.mul_le_mul_left _ (floor p)) a,?_⟩
  have l := Nat.le_trans (Nat.mul_le_mul_right _ (show 2*m ≤ 3*m-t by omega)) b
  have g : 0 < m := by have := p.1; omega
  have u := Nat.mul_lt_mul_of_pos_left p.1 (Nat.pow_pos (by decide : 0 < 3) (n:=odds x t))
  have v := Nat.mul_lt_mul_of_pos_left u (show 0 < 3*m by omega)
  apply Nat.lt_of_mul_lt_mul_left
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt l v) (Nat.le_of_eq (by ac_rfl))

theorem same_count (p : Path m t y x) (q : Path m t y z) (short : t ≤ m) :
    odds x t = odds z t := by
  have bound (u v : Nat) (a : Path m t y u) (b : Path m t y v) :
      odds u t ≤ odds v t := by
    apply Nat.le_of_not_gt
    intro h
    have r := Nat.pow_le_pow_right (by decide : 0 < 3)
      (show odds v t + 1 ≤ odds u t from h)
    rw [Nat.pow_succ'] at r
    have w := Nat.mul_le_mul_right m r
    rw [Nat.mul_assoc] at w
    exact Nat.not_lt_of_ge (Nat.le_trans w (band a short).1) (band b short).2
  exact Nat.le_antisymm (bound x z p q) (bound z x q p)

theorem gap (p : Path m t y x) (q : Path m t y z) (short : t ≤ m) :
    (3*m-t)*(z-x) ≤ t*x := by
  have g := (squeeze p).2
  have f := (squeeze q).1
  rw [← same_count p q short] at f
  have h := Nat.le_trans (Nat.mul_le_mul_left _ f) g
  rw [Nat.mul_left_comm,Nat.mul_left_comm (3*m)] at h
  have u := Nat.le_of_mul_le_mul_left h (Nat.pow_pos (by decide))
  rw [Nat.mul_sub,Nat.sub_mul _ _ x]
  omega

theorem diameter (p : Path m t y x) (q : Path m t y z) : z-x ≤ t := by
  by_cases short : t ≤ m
  · have g := gap p q short
    have l := Nat.le_trans (Nat.mul_le_mul_right _ (show 2*m ≤ 3*m-t by omega)) g
    have v := Nat.le_trans l (Nat.mul_le_mul_left t (Nat.le_of_lt p.1))
    rw [Nat.mul_comm t] at v
    exact Nat.le_of_mul_le_mul_left v (by have := p.1; omega)
  have := floor p
  have := q.1
  omega

theorem odd (p : Path m t y x) (pt : 0 < t) : x%2 = 1 := by
  have g : m ≤ step x := p.2.1 1 pt
  have := p.1
  rcases Nat.mod_two_eq_zero_or_one x with a | a
  · simp [step,a] at g
    omega
  exact a

private theorem cost (p : Path m t y x) (hm : 8 ≤ m) (l : k ≤ t) :
    70*28^k ≤ 99*weight x k := by
  have w := weight_bound x k (fun i h => Nat.le_trans hm (p.2.1 i (by omega)))
  have a := Nat.mul_le_mul_left ((28^k)^2) (p.2.1 _ l)
  have b := Nat.mul_le_mul_left ((weight x k)^2) (Nat.le_of_lt p.1)
  have c := Nat.le_trans (Nat.le_trans a w) b
  rw [← Nat.mul_assoc _ 2 m] at c
  have g := Nat.le_of_mul_le_mul_right c (by omega)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [Nat.mul_pow,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_left (70^2) g)
  rw [Nat.mul_comm _ 2,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

private theorem separate (a k b : Nat) :
    total (fun x => weight x (k+1)) (2*a) (2*b) =
      20*total (fun x => weight x k) a b +
      total (fun j => weight (2*(a+j)+1) (k+1)) 0 b := by
  induction b with
  | zero => simp [total]
  | succ b ih =>
    have e : weight (2*(a+b)) (k+1) = 20*weight (a+b) k := by
      rw [weight]
      have m : (2*(a+b))%2 = 0 := by omega
      have g : step (2*(a+b)) = a+b := by simp [step,m]
      rw [g,show factor (2*(a+b)) = 20 by simp [factor,m]]
    rw [Nat.mul_succ,total,total,ih,total,total,Nat.zero_add,
        show 2*a+(2*b+1) = 2*(a+b)+1 by omega,← Nat.mul_add,e]
    omega

/-- Exact mass of odd inputs in a complete block of binary residues. -/
theorem odd_mass (a k : Nat) :
    total (fun j => weight (2*(a+j)+1) (k+1)) 0 (2^k) = 35*55^k := by
  have h := separate a k (2^k)
  rw [← Nat.pow_succ',mass,mass,Nat.pow_succ] at h
  omega

private theorem unique_indices (xs : List Nat) (f : Nat → Nat) (nd : xs.Nodup)
    (inj : ∀ i ∈ xs, ∀ j ∈ xs, f i = f j → i = j) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih d ?_⟩
    · intro h
      obtain ⟨i,u,e⟩ := List.mem_map.mp h
      exact ne ((inj i (by simp [u]) x (by simp) e) ▸ u)
    intro i a j b
    exact inj i (by simp [a]) j (by simp [b])

private theorem sum_cost (xs : List Nat) (f : Nat → Nat) (c : Nat)
    (h : ∀ x ∈ xs, c ≤ 99*f x) :
    c*xs.length ≤ 99*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    rw [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons,Nat.mul_add]
    omega

theorem strict_diameter (p : Path m t y x) (q : Path m t y z)
    (pt : 0 < t) : z-x < t := by
  by_cases short : t ≤ m
  · have g := gap p q short
    have l := Nat.le_trans (Nat.mul_le_mul_right _ (show 2*m ≤ 3*m-t by omega)) g
    have v := Nat.lt_of_le_of_lt l (Nat.mul_lt_mul_of_pos_left p.1 pt)
    rw [Nat.mul_comm t] at v
    exact Nat.lt_of_mul_lt_mul_left v
  have := floor p
  have := q.1
  omega

private theorem indices (xs : List Nat) (nd : xs.Nodup)
    (ok : ∀ x ∈ xs, Path m t y x) (pt : 0 < t) (z : xs ≠ List.nil) :
    ∃ a : Nat, ∃ js : List Nat, js.Nodup ∧ js.length = xs.length ∧
      ∀ j ∈ js, j < (t+1)/2 ∧ Path m t y (2*(a+j)+1) := by
  let a := xs.min z
  have ha : a ∈ xs := List.min_mem z
  have pa := ok a ha
  have oa := odd pa pt
  let f := fun x : Nat => x/2 - a/2
  have ix (x : Nat) (hx : x ∈ xs) :
      2*(a/2+f x)+1 = x ∧ f x < (t+1)/2 := by
    have low : a ≤ x := List.min_le_of_mem hx
    have hi := strict_diameter pa (ok x hx) pt
    have ox := odd (ok x hx) pt
    unfold f
    omega
  have uniq := unique_indices xs f nd (by
    intro i hi j hj e
    have v := (ix i hi).1
    rw [e] at v
    exact v.symm.trans (ix j hj).1)
  refine ⟨a/2,xs.map f,uniq,List.length_map f,?_⟩
  intro j hj
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
  rw [(ix x hx).1]
  exact ⟨(ix x hx).2,ok x hx⟩

/-- Only odd residues can stay above the floor on the first step. -/
theorem population (xs : List Nat) (nd : xs.Nodup)
    (ok : ∀ x ∈ xs, Path m t y x) (hm : 8 ≤ m)
    (l : k+1 ≤ t) (u : t < 2^(k+1)) :
    10*28^(k+1)*xs.length ≤ 9*55^(k+1) := by
  by_cases z : xs = List.nil
  · rw [z]; simp
  obtain ⟨a,js,uniq,len,ix⟩ := indices xs nd ok (by omega) z
  let g := fun j => weight (2*(a+j)+1) (k+1)
  have pay := sum_cost js g (70*28^(k+1)) (by
    intro j hj
    exact cost (ix j hj).2 hm l)
  have mass_bound := sum_total js g (2^k) uniq (by
    intro j hj
    have := (ix j hj).1
    rw [Nat.pow_succ] at u
    omega)
  unfold g at mass_bound
  rw [odd_mass] at mass_bound
  rw [len] at pay
  have b := Nat.le_trans pay (Nat.mul_le_mul_left 99 mass_bound)
  rw [Nat.mul_assoc] at b
  rw [Nat.mul_assoc,Nat.pow_succ 55]
  omega

theorem packing (xs : List Nat) (nd : xs.Nodup)
    (ok : ∀ x ∈ xs, Path m t y x) (pt : 0 < t) :
    xs.length ≤ (t+1)/2 := by
  by_cases z : xs = List.nil
  · rw [z]; simp
  obtain ⟨a,js,uniq,len,ix⟩ := indices xs nd ok pt z
  have sub : js.length ≤ (List.range ((t+1)/2)).length := by
    apply uniq.length_le_of_subset
    intro j h
    exact List.mem_range.mpr (ix j h).1
  rw [len,List.length_range] at sub
  exact sub

/-- Finite check of the starting shell, floor and common endpoint. -/
def checkPair (f : Nat → Nat → Nat) (m x z t y : Nat) :=
  Bool.and (Bool.and (Nat.ble (x+1) (2*m)) (Nat.ble (z+1) (2*m)))
    (Bool.and ((List.range (t+1)).all (fun i =>
       Bool.and (Nat.ble m (f x i)) (Nat.ble m (f z i))))
      (Bool.and (Nat.beq (f x t) y) (Nat.beq (f z t) y)))

theorem ordinary :
    checkPair run 42491 83835 83839 27 80669 = true ∧
    odds 83835 27 = 17 ∧ odds 83839 27 = 17 := by
  decide

theorem mirror :
    checkPair Mirror.run 3077 5121 5125 25 6568 = true ∧
    Mirror.odds 5121 25 = 16 ∧ 2^25*6568 < 3^16*5121 := by
  decide

theorem translations :
    (checkPair (Family.runB 5) 25831 50951 50971 27 49051 = true ∧
      2*25831*27 < (3*25831-27)*(50971-50951)) ∧
    (checkPair (Family.runB 47) 34363 53417 53511 27 51568 = true ∧
      27 < 53511-53417) := by
  decide

end Collatz.ShellMergers
