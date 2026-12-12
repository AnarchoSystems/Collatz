import Std

/-!
# The mirror map: a sanity check on proof strategies

`Mirror.step` is the map n ↦ n/2 (even) or (3n−1)/2 (odd). On positive integers this is
3n+1 acting on the negative integers, conjugated by n ↦ −n. It has the nontrivial
cycle 5 → 7 → 10 → 5 (`cycle_5`, `never_one`), so the analogue of the Collatz
conjecture is false for it.

The proofs of the density bound (`sparse`, `density`), the light-prefix descent
criterion (`drop`), and the residue sieve (`affine`, `good_descends`) are copied
verbatim from `Core.lean`, with only `step` changed, and they still compile.
So none of those arguments can prove Collatz, on their own or in combination:
anything built from them proves the same thing about a map where it is false.
A proof has to use something that tells +1 apart from −1.
-/

namespace Mirror

def step (n : Nat) := if n % 2 = 0 then n / 2 else (3*n-1)/2

inductive ReachesOne : Nat → Prop where
  | one : ReachesOne 1
  | back {n} : ReachesOne (step n) → ReachesOne n

def run (n : Nat) : Nat → Nat
  | 0 => n
  | t+1 => run (step n) t

def odds (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => n % 2 + odds (step n) k

theorem run_add (n a b : Nat) : run n (a+b) = run (run n a) b := by
  induction a generalizing n with
  | zero => simp [run]
  | succ a ih => rw [Nat.succ_add, run, ih]; rfl

theorem odds_add (n a b : Nat) :
    odds n (a+b) = odds n a + odds (run n a) b := by
  induction a generalizing n with
  | zero => simp [odds, run]
  | succ a ih => rw [Nat.succ_add, odds, ih, odds, run, Nat.add_assoc]

theorem odds_le (n k : Nat) : odds n k ≤ k := by
  induction k generalizing n with
  | zero => simp [odds]
  | succ k ih => rw [odds]; specialize ih (step n); omega

theorem rewind (n t : Nat) (h : ReachesOne (run n t)) : ReachesOne n := by
  induction t generalizing n with
  | zero => exact h
  | succ t ih => exact .back (ih (step n) h)

theorem hits (n : Nat) (h : ReachesOne n) : ∃ t, run n t = 1 := by
  induction h with
  | one => exact ⟨0,rfl⟩
  | back _ ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨t+1,ht⟩

def factor (n : Nat) := if n % 2 = 0 then 20 else 35

def weight (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => factor n * weight (step n) k

theorem step_bound (n : Nat) (h : 8 ≤ n) :
    28^2 * step n ≤ (factor n)^2 * n := by
  unfold step factor
  split <;> omega

def Stays (b n k : Nat) := ∀ t ≤ k, b ≤ run n t

theorem weight_bound (n k : Nat) (h : Stays 8 n k) :
    (28^k)^2 * run n k ≤ (weight n k)^2 * n := by
  induction k generalizing n with
  | zero => simp [run, weight]
  | succ k ih =>
    have hs : Stays 8 (step n) k := fun t ht => h (t+1) (by omega)
    have a := Nat.mul_le_mul_left (28^2) (ih _ hs)
    have b := Nat.mul_le_mul_left ((weight (step n) k)^2) (step_bound n (h 0 (by omega)))
    rw [run, weight, Nat.pow_succ 28 k, Nat.mul_pow, Nat.mul_pow]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at a b ⊢
    exact Nat.le_trans a b

theorem costly (n k : Nat) (hn : 8 ≤ n) (h : Stays n n k) :
    28^k ≤ weight n k := by
  have b := weight_bound n k (fun t ht => Nat.le_trans hn (h t ht))
  have a := Nat.mul_le_mul_left ((28^k)^2) (h k (Nat.le_refl k))
  have c := Nat.le_of_mul_le_mul_right (Nat.le_trans a b) (by omega)
  rw [Nat.pow_two, Nat.pow_two] at c
  exact Nat.le_of_not_gt (fun hlt => Nat.not_lt_of_ge c (Nat.mul_self_lt_mul_self hlt))

theorem paired (n d k : Nat) (hd : d % 2 = 1) :
    weight n (k+1) + weight (n + 2^k*d) (k+1) = 55 * weight n k := by
  induction k generalizing n d with
  | zero =>
    simp only [weight, Nat.pow_zero, Nat.one_mul, Nat.mul_one, factor]
    split <;> split <;> omega
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm]
    have e : factor (n + 2^k*d*2) = factor n := by
      unfold factor
      split <;> split <;> omega
    have s : ∃ c, c % 2 = 1 ∧ step (n + 2^k*d*2) = step n + 2^k*c := by
      by_cases h : n % 2 = 0
      · refine ⟨d, hd, ?_⟩
        unfold step
        split <;> omega
      · refine ⟨d*3, by omega, ?_⟩
        rw [← Nat.mul_assoc]
        unfold step
        split <;> omega
    obtain ⟨c, hc, he⟩ := s
    have pair := ih (step n) c hc
    simp only [weight, e, he] at pair ⊢
    rw [← Nat.left_distrib, pair, Nat.mul_left_comm]

def total (f : Nat → Nat) (a : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => total f a m + f (a+m)

theorem split_total (f : Nat → Nat) (a m r : Nat) :
    total f a (m+r) = total f a m + total f (a+m) r := by
  induction r with
  | zero => simp [total]
  | succ r ih => rw [Nat.add_succ, total, ih]; simp only [total, Nat.add_assoc]

theorem mass (a k : Nat) : total (fun n => weight n k) a (2^k) = 55^k := by
  induction k with
  | zero => simp [total, weight]
  | succ k ih =>
    have pairs (m : Nat) :
        total (fun n => weight n (k+1)) a m +
        total (fun n => weight n (k+1)) (a+2^k) m =
        55 * total (fun n => weight n k) a m := by
      induction m with
      | zero => simp [total]
      | succ m im =>
        have p := paired (a+m) 1 k rfl
        rw [Nat.mul_one, Nat.add_right_comm a] at p
        simp only [total]
        omega
    rw [Nat.pow_succ 2 k, Nat.mul_two, split_total, pairs, ih, Nat.pow_succ, Nat.mul_comm]

open Classical in
noncomputable def survivors (a m k : Nat) :=
  total (fun n => if Stays n n k then 1 else 0) a m

theorem sparse (a k : Nat) (ha : 8 ≤ a) :
    28^k * survivors a (2^k) k ≤ 55^k := by
  rw [← mass a k]
  unfold survivors
  generalize 2^k = m
  induction m with
  | zero => simp [total]
  | succ m ih =>
    simp only [total, Nat.left_distrib]
    apply Nat.add_le_add ih
    split
    · rw [Nat.mul_one]
      exact costly _ _ (by omega) (by assumption)
    · simp

theorem density (a k : Nat) (ha : 8 ≤ a) :
    56^k * survivors a (2^k) k ≤ 55^k * 2^k := by
  have h := Nat.mul_le_mul_left (2^k) (sparse a k ha)
  rw [show 56 = 2*28 from rfl, Nat.mul_pow, Nat.mul_assoc, Nat.mul_comm (55^k)]
  exact h

theorem weight_exact (n k : Nat) :
    weight n k = 35^(odds n k) * 20^(k - odds n k) := by
  induction k generalizing n with
  | zero => simp [weight, odds]
  | succ k ih =>
    have h := odds_le (step n) k
    rw [weight, odds, ih]
    unfold factor
    split
    · rename_i e
      rw [e, Nat.zero_add, show k+1-odds (step n) k = k-odds (step n) k+1 by omega,
          Nat.pow_succ]
      ac_rfl
    · rw [show n%2 = 1 by omega, Nat.add_comm 1, Nat.pow_succ, Nat.add_sub_add_right]
      ac_rfl

theorem weight_mono (i j k : Nat) (h : i ≤ j) (hj : j ≤ k) :
    35^i * 20^(k-i) ≤ 35^j * 20^(k-j) := by
  have a := Nat.pow_le_pow_left (show 20 ≤ 35 by decide) (j-i)
  have b := Nat.mul_le_mul_right (20^(k-j)) (Nat.mul_le_mul_left (35^i) a)
  rw [← Nat.pow_add, Nat.add_sub_of_le h, Nat.mul_assoc, ← Nat.pow_add,
      show j-i+(k-j) = k-i by omega] at b
  exact b

theorem drop (n q : Nat) (hn : 8 ≤ n) (hq : 0 < q)
    (light : odds n (5*q) ≤ 3*q) : ∃ t, run n t < n := by
  apply Classical.byContradiction
  intro no
  have s : Stays n n (5*q) := fun t _ => Nat.le_of_not_gt (fun h => no ⟨t,h⟩)
  have b := costly _ _ hn s
  rw [weight_exact] at b
  have c := Nat.le_trans b (weight_mono _ _ _ light (by omega))
  rw [show 5*q-3*q = 2*q by omega, Nat.pow_mul, Nat.pow_mul, Nat.pow_mul,
      ← Nat.mul_pow] at c
  exact Nat.not_lt_of_ge c (Nat.pow_lt_pow_left (by decide) (by omega))

theorem affine (r j k : Nat) :
    run (r + 2^k*j) k = run r k + 3^(odds r k) * j := by
  induction k generalizing r j with
  | zero => simp [run, odds]
  | succ k ih =>
    have p : 2^(k+1)*j = 2*(2^k*j) := by rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    by_cases h : r % 2 = 0
    · have s : step (r + 2^(k+1)*j) = step r + 2^k*j := by
        rw [p]; generalize 2^k*j = x; unfold step; split <;> (try split) <;> omega
      rw [run, run, s, ih, odds, h, Nat.zero_add]
    · have s : step (r + 2^(k+1)*j) = step r + 2^k*(3*j) := by
        rw [p, Nat.mul_left_comm (2^k) 3 j]
        generalize 2^k*j = x; unfold step; split <;> (try split) <;> omega
      rw [run, run, s, ih, odds, show r % 2 = 1 by omega, Nat.add_comm 1, Nat.pow_succ,
        Nat.mul_assoc]

def Good (k r : Nat) : Prop := ∃ t, t ≤ k ∧ 3^(odds r t) < 2^t ∧ run r t ≤ r

theorem good_descends (k n : Nat) (hn : 2^k ≤ n) (g : Good k (n % 2^k)) :
    ∃ t, run n t < n := by
  obtain ⟨t, ht, a, b⟩ := g
  have hk : 0 < 2^k := Nat.pow_pos (by decide)
  have hJ : 0 < n / 2^k := Nat.div_pos hn hk
  have hX : 0 < 2^(k-t) * (n / 2^k) := Nat.mul_pos (Nat.pow_pos (by decide)) hJ
  have e : n = n % 2^k + 2^t * (2^(k-t) * (n / 2^k)) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le ht]
    exact (Nat.mod_add_div n (2^k)).symm
  generalize n % 2^k = r at e a b
  generalize 2^(k-t) * (n / 2^k) = X at e hX
  subst e
  refine ⟨t, ?_⟩
  rw [affine]
  have := Nat.mul_lt_mul_of_pos_right a hX
  omega

/-! ## The mirror conjecture is false -/

theorem cycle_5 : run 5 3 = 5 := by decide

theorem orbit_5 (t : Nat) : run 5 t = 5 ∨ run 5 t = 7 ∨ run 5 t = 10 := by
  have h : ∀ t, (run 5 t = 5 ∨ run 5 t = 7 ∨ run 5 t = 10) ∧
      (run 7 t = 5 ∨ run 7 t = 7 ∨ run 7 t = 10) ∧
      (run 10 t = 5 ∨ run 10 t = 7 ∨ run 10 t = 10) := by
    intro t
    induction t with
    | zero => simp [run]
    | succ t ih =>
      obtain ⟨a, b, c⟩ := ih
      exact ⟨b, c, a⟩
  exact (h t).1

theorem never_one : ¬ ReachesOne 5 := by
  intro h
  obtain ⟨t, e⟩ := hits 5 h
  rcases orbit_5 t with x | x | x <;> omega

theorem mirror_conjecture_false : ¬ ∀ n : Nat, 0 < n → ReachesOne n :=
  fun h => never_one (h 5 (by decide))

end Mirror
