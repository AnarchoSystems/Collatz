import obstructions.neighbors.Boundaries

/-!
Test the neighbor criterion at a time limit computable from the size of
the input. On a residue class mod 2^k the three trajectories are affine
for the first k steps. We count residues where the middle trajectory
has a different slope from either neighbor.
-/
namespace Collatz.Horizon

open Boundaries

theorem shift_odds (x k j : Nat) : odds (x + 2^k*j) k = odds x k := by
  induction k generalizing x j with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm,odds,odds.eq_2 x k]
    have e : (x+2^k*j*2)%2 = x%2 := by omega
    rw [e]
    by_cases h : x%2 = 0
    · have a : step (x+2^k*j*2) = step x + 2^k*j := by
        unfold step; split <;> omega
      rw [a,ih]
    · have a : step (x+2^k*j*2) = step x + 2^k*(j*3) := by
        rw [← Nat.mul_assoc]
        unfold step; split <;> omega
      rw [a,ih]

theorem flip (x k : Nat) :
    odds (x+2^k) (k+1) = odds x k + (1-run x k%2) := by
  have v := odd_pow (odds x k)
  have f := affine x 1 k
  have e := shift_odds x k 1
  simp only [Nat.mul_one] at f e
  rw [odds_add,e,f,odds,odds]
  omega

def lead (x y z : Nat) := (y-x)*(y-z)
def massAt (i k : Nat) := lead (odds (2*i) k) (odds (2*i+1) k) (odds (2*i+2) k)

-- Adding an extra bit to the inputs flips all three next parity bits.
-- Whichever direction the two gaps move, they move together or stay put.
theorem pair_lead (x y z a b c : Nat) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) :
    2*lead x y z ≤ lead (x+a) (y+b) (z+c) +
      lead (x+(1-a)) (y+(1-b)) (z+(1-c)) := by
  unfold lead
  by_cases u : x < y
  case neg => rw [Nat.sub_eq_zero_of_le (by omega : y ≤ x),Nat.zero_mul,Nat.mul_zero]; omega
  by_cases v : z < y
  case neg => rw [Nat.sub_eq_zero_of_le (by omega : y ≤ z),Nat.mul_zero,Nat.mul_zero]; omega
  have aux (i d : Nat) (l : i < y) (hd : d ≤ 1) :
      y+b-(i+d) + (y+(1-b)-(i+(1-d))) = 2*(y-i) := by omega
  have r := aux x a u ha
  have s := aux z c v hc
  generalize e : y+b-(x+a) = A, f : y+(1-b)-(x+(1-a)) = B,
    g : y+b-(z+c) = C, h : y+(1-b)-(z+(1-c)) = D at *
  have cross (i j k l : Nat) (a : i ≤ j) (b : k ≤ l) :
      i*l+j*k ≤ i*k+j*l := by
    have d := Nat.mul_le_mul_right (l-k) a
    rw [Nat.mul_sub,Nat.mul_sub] at d
    have := Nat.mul_le_mul_left i b
    have := Nat.mul_le_mul_left j b
    omega
  have w : A*D+B*C ≤ A*C+B*D := by
    by_cases t : b = 0
    · exact cross _ _ _ _ (by omega) (by omega)
    · rw [Nat.add_comm,Nat.add_comm (A*C)]
      exact cross _ _ _ _ (by omega) (by omega)
  have k : (A+B)*(C+D) = 2*(y-x)*(2*(y-z)) := by rw [r,s]
  rw [Nat.right_distrib,Nat.left_distrib,Nat.left_distrib,Nat.mul_mul_mul_comm 2] at k
  omega

theorem pair_mass (i k : Nat) :
    2*massAt i (k+1) ≤ massAt i (k+2) + massAt (i+2^k) (k+2) := by
  have next (x j : Nat) : odds x (j+1) = odds x j + run x j%2 := by
    rw [odds_add,odds,odds,Nat.add_zero]
  unfold massAt
  rw [Nat.left_distrib,← Nat.pow_succ',Nat.add_right_comm _ (2^(k+1)) 1,
    Nat.add_right_comm _ (2^(k+1)) 2,flip,flip,flip,
    next _ (k+1),next _ (k+1),next _ (k+1)]
  exact pair_lead _ _ _ _ _ _ (by omega) (by omega) (by omega)

theorem abundance (k : Nat) :
    2^k ≤ total (fun i => massAt i (k+1)) 1 (2^k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ',Nat.two_mul,split_total]
    have w (n : Nat) : 2*total (fun i => massAt i (k+1)) 1 n ≤
        total (fun i => massAt i (k+2)) 1 n +
        total (fun i => massAt i (k+2)) (1+2^k) n := by
      induction n with
      | zero => simp [total]
      | succ n h =>
        have a := pair_mass (1+n) k
        rw [Nat.add_right_comm 1 n] at a
        simp only [total]
        omega
    specialize w (2^k)
    rw [← Nat.two_mul]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 ih) w

-- In a progression with stride 2^k, a meeting at unequal times
-- can occur at only one index. The earlier iterate has an even slope.
def line (x k t j : Nat) := run (x+2^k*j) t

theorem line_eq (x k t j : Nat) (l : t ≤ k) :
    line x k t j = run x t + (3^(odds x t)*2^(k-t))*j := by
  unfold line
  have e : 2^k = 2^t*2^(k-t) := by rw [← Nat.pow_add,Nat.add_sub_of_le l]
  rw [e,Nat.mul_assoc,affine,← Nat.mul_assoc]

theorem slopes (x y k t : Nat) (l : t ≤ k) (ne : odds x k ≠ odds y k) :
    3^(odds x k)*2^(k-k) ≠ 3^(odds y t)*2^(k-t) := by
  rw [Nat.sub_self,Nat.pow_zero,Nat.mul_one]
  by_cases h : t = k
  · subst t
    rw [Nat.sub_self,Nat.pow_zero,Nat.mul_one]
    rcases Nat.lt_or_gt_of_ne ne with a|a
    · exact Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) a)
    · exact Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide) a)
  obtain ⟨d,r⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k-t by omega)
  rw [r,Nat.add_comm 1,Nat.pow_succ,← Nat.mul_assoc]
  have := odd_pow (odds x k)
  omega

theorem unique_intersection {x y k t i j : Nat} (l : t ≤ k) (ne : odds x k ≠ odds y k)
    (a : line x k k i = line y k t i) (b : line x k k j = line y k t j) : i = j := by
  rw [line_eq _ _ _ _ (Nat.le_refl k),line_eq _ _ _ _ l] at a b
  have n := slopes x y k t l ne
  generalize 3^(odds x k)*2^(k-k) = A,3^(odds y t)*2^(k-t) = B at *
  have aux (s v : Nat) (lt : s < v) (e : run x k+A*s = run y t+B*s)
      (f : run x k+A*v = run y t+B*v) : False := by
    apply n
    apply Nat.eq_of_mul_eq_mul_right (show 0 < v-s by omega)
    rw [Nat.mul_sub,Nat.mul_sub]
    omega
  rcases Nat.lt_trichotomy i j with u|u|u
  · exact False.elim (aux _ _ u a b)
  · exact u
  · exact False.elim (aux _ _ u b a)

theorem last_hit {x y k : Nat} (h : joins x y k = true) :
    (∃ t ≤ k, run x k = run y t) ∨ (∃ t ≤ k, run y k = run x t) := by
  simp only [joins,List.any_eq_true,List.mem_range,beq_iff_eq] at h
  obtain ⟨i,l,j,r,e⟩ := h
  rcases Nat.le_total j i with a|a
  · exact .inl ⟨j+(k-i),by omega,by rw [run_add,← e,← run_add,Nat.add_sub_of_le (by omega)]⟩
  · exact .inr ⟨i+(k-j),by omega,by rw [run_add,e,← run_add,Nat.add_sub_of_le (by omega)]⟩

-- A finite list covers all exceptional indices for the indicated
-- orientation of the meeting. It contains at most one per time.
theorem exceptions (x y k : Nat) (ne : odds x k ≠ odds y k) :
    ∃ xs : List Nat, xs.length = k+1 ∧
      ∀ j t, t ≤ k → line x k k j = line y k t j → j ∈ xs := by
  classical
  let f := fun t => if h : ∃ j, line x k k j = line y k t j then h.choose else 0
  refine ⟨(List.range (k+1)).map f,by simp,fun j t l e => ?_⟩
  have v : ∃ i, line x k k i = line y k t i := ⟨j,e⟩
  refine List.mem_map.mpr ⟨t,List.mem_range.mpr (by omega),?_⟩
  unfold f
  rw [dite_eq_left v]
  exact unique_intersection l ne v.choose_spec e

theorem excluded (x y k : Nat) (ne : odds x k ≠ odds y k) :
    ∃ xs : List Nat, xs.length = 2*(k+1) ∧
      ∀ j, joins (x+2^k*j) (y+2^k*j) k = true → j ∈ xs := by
  obtain ⟨a,l,h⟩ := exceptions x y k ne
  obtain ⟨b,r,g⟩ := exceptions y x k (Ne.symm ne)
  refine ⟨a++b,by rw [List.length_append]; omega,fun j e => List.mem_append.mpr ?_⟩
  rcases last_hit e with ⟨t,f,w⟩|⟨t,f,w⟩
  · exact .inl (h j t f w)
  · exact .inr (g j t f w)

theorem covered (f : Nat → Nat) (xs : List Nat) (h : ∀ i, f i = 0 → i ∈ xs) (n : Nat) :
    n ≤ total f 0 n + xs.length := by
  let p := fun i => decide (f i = 0)
  have nd : ((List.range n).filter p).Nodup := List.filter_sublist.nodup List.nodup_range
  have size := nd.length_le_of_subset
    (l₂:=xs) (fun i hi => h i (of_decide_eq_true (List.mem_filter.mp hi).2))
  suffices n ≤ total f 0 n + ((List.range n).filter p).length by omega
  clear size nd
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total,Nat.zero_add,List.range_succ,List.filter_append,List.length_append]
    by_cases e : f n = 0
    · simp [p,e] at *; omega
    · omega

theorem column_count (i k n : Nat)
    (l : odds (2*i+1) (k+1) ≠ odds (2*i) (k+1))
    (r : odds (2*i+1) (k+1) ≠ odds (2*i+2) (k+1)) :
    n ≤ total (fun j => separated (i+2^k*j) (k+1)) 0 (n+4*(k+2)) := by
  obtain ⟨a,u,f⟩ := excluded _ _ _ l
  obtain ⟨b,v,g⟩ := excluded _ _ _ r
  have h (j : Nat) (e : separated (i+2^k*j) (k+1) = 0) : j ∈ a++b := by
    unfold separated at e
    rw [Nat.left_distrib,← Nat.mul_assoc,← Nat.pow_succ',Nat.add_right_comm _ (2^(k+1)*j) 1,
      Nat.add_right_comm _ (2^(k+1)*j) 2] at e
    apply List.mem_append.mpr
    split at e
    · rename_i c
      exact (Bool.or_eq_true_iff.mp c).imp (f j) (g j)
    · contradiction
  have c := covered _ _ h (n+4*(k+2))
  rw [List.length_append] at c
  omega

theorem column (i k n : Nat) :
    n * massAt i (k+1) ≤ (k+1)^2 * total
      (fun j => separated (i+2^k*j) (k+1)) 0 (n+4*(k+2)) := by
  by_cases z : massAt i (k+1) = 0
  · rw [z,Nat.mul_zero]; exact Nat.zero_le _
  have aux (x y w : Nat) (h : lead x y w ≠ 0) : y ≠ x ∧ y ≠ w := by
    constructor <;> intro e <;> simp [lead,e] at h
  obtain ⟨l,r⟩ := aux _ _ _ (show lead _ _ _ ≠ 0 from z)
  rw [Nat.mul_comm n]
  apply Nat.mul_le_mul _ (column_count i k n l r)
  have b := odds_le (2*i+1) (k+1)
  unfold massAt lead
  rw [Nat.pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem rectangle (f : Nat → Nat) (w h : Nat) :
    total (fun i => total (fun j => f (i+w*j)) 0 h) 1 w = total f 1 (w*h) := by
  induction h with
  | zero =>
    simp only [total,Nat.mul_zero,sum_constant]
  | succ h ih =>
    simp only [total.eq_2,Nat.zero_add]
    rw [sum_plus,ih,Nat.mul_succ,split_total]
    have aux (l : Nat) : total (fun i => f (i+w*h)) 1 l = total f (1+w*h) l := by
      induction l with
      | zero => rfl
      | succ l il => rw [total,total.eq_2 f,il,Nat.add_right_comm 1 l]
    rw [aux]

/-- At time k+1, in (n+4(k+2)) blocks of 2^k consecutive indices,
    at least n*2^k/(k+1)^2 odd starts miss both neighbors. -/
theorem horizon (k n : Nat) :
    n*2^k ≤ (k+1)^2 * score (2^k*(n+4*(k+2))) (k+1) := by
  have h := sum_mono 1 (2^k) (fun i => column i k n)
  rw [sum_scale,sum_scale,rectangle (fun i => separated i (k+1))] at h
  exact Nat.le_trans (Nat.mul_le_mul_left n (abundance k)) h

theorem extend_score (N k C : Nat) (big : 2^k*(8*(k+2)) ≤ N)
    (bound : ∀ n, n*2^k ≤ C*score (2^k*(n+4*(k+2))) (k+1)) :
    N ≤ 3*C*score N (k+1) := by
  let m := N/2^k
  let n := m-4*(k+2)
  have p := Nat.pow_pos (by decide : 0 < 2) (n:=k)
  have l : 8*(k+2) ≤ m := (Nat.le_div_iff_mul_le p).mpr (by rw [Nat.mul_comm]; exact big)
  have a : m+1 ≤ 3*n := by unfold n; omega
  have high := Nat.le_trans (Nat.le_of_lt (Nat.lt_mul_div_succ N p))
    (Nat.mul_le_mul_left (2^k) a)
  have low := Nat.mul_div_le N (2^k)
  have h := bound n
  rw [show n+4*(k+2) = m by unfold n; omega] at h
  have mono : score (2^k*m) (k+1) ≤ score N (k+1) := by
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le low
    unfold score m
    conv => rhs; rw [e,split_total]
    exact Nat.le_add_right ..
  rw [Nat.mul_left_comm,Nat.mul_comm (2^k)] at high
  rw [Nat.mul_assoc]
  exact Nat.le_trans high (Nat.mul_le_mul_left _ (Nat.le_trans h (Nat.mul_le_mul_left _ mono)))

theorem short_score (N k : Nat) (big : 2^k*(8*(k+2)) ≤ N) :
    N ≤ 3*(k+1)^2*score N (k+1) := by
  exact extend_score N k _ big (horizon k)

theorem cutoff (N k : Nat) (big : 2^k*(8*(k+2)) ≤ N)
    (poly : 81*(k+1)^8 ≤ N) : N^3 ≤ (score N (k+1))^4 := by
  have l := Nat.pow_le_pow_left (short_score N k big) 4
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul] at l
  have p : 0 < N := Nat.lt_of_lt_of_le
    (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) poly
  apply Nat.le_of_mul_le_mul_left _ p
  rw [← Nat.pow_succ']
  exact Nat.le_trans l (Nat.mul_le_mul_right _ poly)

end Collatz.Horizon
