import Std

/-!
# Collatz: reformulations, obstructions, and partial results

Everything here is fully proved: no `sorry`, only the standard axioms.
The Collatz conjecture itself is NOT proved, and it is still an open problem.
`Conjecture` is the full statement. The theorems below turn it into
equivalent statements, prove partial results, or show that a natural
proof strategy cannot work.

Map: `step` is the shortcut map n ↦ n/2 (even) or (3n+1)/2 (odd).

## What is proved
* `conjecture_iff_stopping`: the conjecture ⟺ every n > 1 eventually drops below n.
* `parity_criterion`: the conjecture ⟺ every n ≥ 8 has a prefix of 5q steps with ≤ 3q odd steps.
* `of_peaks`: descent by complete rise-and-fall blocks ⇒ the conjecture.
* `reduction`: only n ≡ 3 (mod 4) need to be handled (strong-induction form).
* `sieve_mod`, `sieve_10`: only the residues mod 2^k in `survivorsMod k` need to be handled;
  for k = 10 that is 64 of the 1024 residues, all checked by the kernel.
* `affine`: n ↦ run n k is an exact affine map on each residue class mod 2^k.
* `sparse`, `density`: among any 2^k consecutive numbers ≥ 8, at most a fraction
  (55/56)^k fail to drop within k steps (a Terras-style "almost all" result).
* `cycle_eq`, `cycle_ratio`: any cycle with k steps and o odd steps has 3^o < 2^k.
* `cycle_bound`: if every element of the cycle is ≥ N, then 2^k · N^o ≤ (3N+1)^o.
* `no_short_cycles`: every n < 2^16 reaches 1, and a nontrivial cycle must
  have at least 485 shortcut steps (k ≥ 485, which is k + o ≥ 791 standard steps).

* `conjecture_iff_split`: the conjecture ⟺ `NoDivergence` ∧ `NoNontrivialCycle`.
* `no_drop_bound`: an n with no descent within t steps has 2^t · n^o ≤ (3n+1)^o.

## Obstructions (strategies that provably fail)
* `no_uniform_descent`: no fixed number of steps makes every n > 1 drop.
* `no_uniform_peaks`: no fixed number of peak blocks makes every odd n > 1 drop.
* `Mirror.lean`: the density bound, the light-prefix descent and the sieve all hold
  verbatim for the 3n−1 map, which has the cycle 5 → 7 → 10. So these tools cannot
  prove `NoNontrivialCycle`. Only sign-sensitive facts (like `cycle_ratio`) can.
* The density bound is only ever "almost all". Getting from "almost all" to "all"
  is exactly the open part.

## Dead ends (for the next attempt)
* Any fixed step bound or fixed block bound fails (`no_uniform_*`).
* Counting or weight arguments give density statements only. They cannot rule out a
  single exceptional orbit, so on their own they cannot close the gap.
* Criteria proved two-way (`parity_criterion`, `conjecture_iff_stopping`) are
  restatements. Proving their right-hand side is the whole problem.
* The cycle side reduces to Diophantine approximation of log 3 / log 2. Better
  bounds need a larger verified N (and continued fractions), not a new idea.
  Ruling out all cycles is itself open (the known results on m-cycles use Baker-type
  bounds). Even that would leave divergent orbits untouched.

## The open statement
`FiniteStoppingTime` (equivalently `Conjecture`). Any route here eventually has to
prove it, or one of the hypotheses of `sieve_10`, `of_light` or `of_peaks`.
-/

namespace Collatz

/-! ## Basic definitions -/

-- Combine an odd step with its mandatory halving.
def step (n : Nat) := if n % 2 = 0 then n / 2 else (3*n+1)/2

inductive ReachesOne : Nat → Prop where
  | one : ReachesOne 1
  | back {n} : ReachesOne (step n) → ReachesOne n

def Conjecture := ∀ n : Nat, 0 < n → ReachesOne n

def run (n : Nat) : Nat → Nat
  | 0 => n
  | t+1 => run (step n) t

-- Number of odd steps among the first k.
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

theorem step_pos (n : Nat) (hn : 0 < n) : 0 < step n := by
  unfold step
  split <;> omega

theorem run_pos (n t : Nat) (hn : 0 < n) : 0 < run n t := by
  induction t generalizing n with
  | zero => exact hn
  | succ t ih => exact ih _ (step_pos n hn)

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

theorem odd_pow (a : Nat) : 3^a%2 = 1 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Nat.pow_succ]; omega

/-! ## The open statement -/

-- Every n > 1 eventually drops below its starting value.
def FiniteStoppingTime := ∀ n : Nat, 1 < n → ∃ t, run n t < n

-- Descent for every n > 1 gives the conjecture by strong induction.
theorem of_descent (h : ∀ n : Nat, 1 < n → (∀ m, 0 < m → m < n → ReachesOne m) →
    ReachesOne n) : Conjecture := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n = 1
    · subst n; exact .one
    exact h n (by omega) (fun m hm hl => ih m hl hm)

theorem conjecture_iff_stopping : Conjecture ↔ FiniteStoppingTime := by
  constructor
  · intro h n hn
    obtain ⟨t,e⟩ := hits n (h n (by omega))
    exact ⟨t, by omega⟩
  · intro h
    apply of_descent
    intro n hn ih
    obtain ⟨t,ht⟩ := h n hn
    exact rewind n t (ih _ (run_pos n t (by omega)) ht)

/-! ## Attempt 1: strong induction leaves only n ≡ 3 (mod 4) -/

theorem reduction
    (hard : ∀ k : Nat, (∀ m, 0 < m → m < 4*k+3 → ReachesOne m) →
      ReachesOne (4*k+3)) (n : Nat) (pos : 0 < n) : ReachesOne n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases base : n = 1
    · subst n
      exact .one
    by_cases even : n % 2 = 0
    · apply ReachesOne.back
      simp only [step, ite_eq_left even]
      exact ih _ (by omega) (by omega)
    by_cases odd3 : n % 4 = 3
    · have h : n = 4*(n/4)+3 := by omega
      rw [h]
      apply hard
      intro m hp hl
      exact ih m (by omega) hp
    apply ReachesOne.back
    apply ReachesOne.back
    have e : (3*n+1)/2 % 2 = 0 := by omega
    simp only [step, ite_eq_right even, ite_eq_left e]
    exact ih _ (by omega) (by omega)

/-! ## Attempt 2: no fixed number of steps always gives descent -/

theorem rising (k m t : Nat) (hm : 2 ≤ m) (ht : t ≤ k) :
    2^k*m-1 ≤ run (2^k*m-1) t := by
  induction k generalizing m t with
  | zero =>
    have : t = 0 := by omega
    subst t
    exact Nat.le_refl _
  | succ k ih =>
    cases t with
    | zero => exact Nat.le_refl _
    | succ t =>
      have h := ih (3*m) t (by omega) (by omega)
      rw [run, Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm _ 2]
      rw [Nat.mul_left_comm] at h
      have hp : 0 < 2^k*m := Nat.mul_pos (by exact Nat.pow_pos (by decide)) (by omega)
      have eq : step (2*(2^k*m)-1) = 3*(2^k*m)-1 := by
        unfold step
        split <;> omega
      rw [eq]
      omega

theorem no_uniform_descent (k : Nat) :
    ∃ n : Nat, 1 < n ∧ ∀ t ≤ k, n ≤ run n t := by
  refine ⟨2^k*3-1, ?_, fun t ht => rising k 3 t (by decide) ht⟩
  have hp : 0 < 2^k := Nat.pow_pos (by decide)
  omega

/-! ## Attempt 3: weighted counting, "almost all n drop"

  A weighted count of starts that have not yet descended.
  The factors 20/28 and 35/28 dominate the square roots of the
  even and odd growth factors above 8. Their mean is 55/56. -/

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

-- The two lifts agree on k decisions and disagree on decision k+1.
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

-- Number of n in [a, a+m) that have not dropped below n within k steps.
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

-- survivors / 2^k ≤ (55/56)^k, which tends to 0: almost all n drop.
theorem density (a k : Nat) (ha : 8 ≤ a) :
    56^k * survivors a (2^k) k ≤ 55^k * 2^k := by
  have h := Nat.mul_le_mul_left (2^k) (sparse a k ha)
  rw [show 56 = 2*28 from rfl, Nat.mul_pow, Nat.mul_assoc, Nat.mul_comm (55^k)]
  exact h

/-! ## Attempt 4: few odd steps force descent (a reformulation) -/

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

-- Even one sufficiently light prefix forces a strict drop.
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

theorem small (n : Nat) (hn : 0 < n) (h : n < 8) : ReachesOne n := by
  have c : ∀ i : Fin 8, 0 < i.val → run i.val 12 = 1 ∨ run i.val 13 = 1 := by decide
  rcases c ⟨n,h⟩ hn with e | e
  · exact rewind n 12 (e.symm ▸ ReachesOne.one)
  · exact rewind n 13 (e.symm ▸ ReachesOne.one)

theorem of_light (h : ∀ n : Nat, 8 ≤ n → ∃ q, 0 < q ∧ odds n (5*q) ≤ 3*q) :
    Conjecture := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n < 8
    · exact small n hn b
    obtain ⟨q,hq,l⟩ := h n (by omega)
    obtain ⟨t,ht⟩ := drop n q (by omega) hq l
    exact rewind n t (ih _ ht (run_pos n t hn))

theorem tail_ones (k : Nat) : odds 1 (2*k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, odds_add, show run 1 2 = 1 by rfl,
      show odds 1 2 = 1 by rfl, ih, Nat.add_comm]

theorem light_of_hits (n : Nat) (h : ReachesOne n) :
    ∃ q, 0 < q ∧ odds n (5*q) ≤ 3*q := by
  obtain ⟨t,e⟩ := hits n h
  refine ⟨t+2, by omega, ?_⟩
  rw [show 5*(t+2) = t+2*(2*t+5) by omega, odds_add, e, tail_ones]
  have := odds_le n t
  omega

-- The two-way equivalence: this criterion is a restatement, not progress.
theorem parity_criterion : Conjecture ↔
    ∀ n : Nat, 8 ≤ n → ∃ q, 0 < q ∧ odds n (5*q) ≤ 3*q :=
  ⟨fun h n hn => light_of_hits n (h n (by omega)), of_light⟩

/-! ## Attempt 5: rise-and-fall blocks ("peaks") -/

-- Compress consecutive odd steps, then consecutive halvings.
theorem climb (a m : Nat) (hm : 0 < m) :
    run (2^a*m-1) a = 3^a*m-1 ∧ odds (2^a*m-1) a = a := by
  induction a generalizing m with
  | zero => simp [run, odds]
  | succ a ih =>
    have hp : 0 < 2^a*m := Nat.mul_pos (Nat.pow_pos (by decide)) hm
    have e : (2^a*m*2-1)%2 = 1 := by omega
    have s : step (2^a*m*2-1) = 2^a*(m*3)-1 := by
      rw [← Nat.mul_assoc]
      unfold step
      split <;> omega
    rw [Nat.pow_succ 2, Nat.mul_right_comm, run, odds, s, e,
        Nat.pow_succ 3, Nat.mul_right_comm (3^a), Nat.mul_assoc]
    obtain ⟨x,y⟩ := ih (m*3) (by omega)
    rw [x,y,Nat.add_comm 1]
    exact ⟨rfl,rfl⟩

theorem fall (b u : Nat) :
    run (2^b*u) b = u ∧ odds (2^b*u) b = 0 := by
  induction b with
  | zero => simp [run, odds]
  | succ b ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm, run, odds]
    have s : step (2^b*u*2) = 2^b*u := by unfold step; split <;> omega
    rw [s, Nat.mul_mod_left, Nat.zero_add]
    exact ih

theorem block (a b m u : Nat) (hm : 0 < m) (eq : 3^a*m = 2^b*u+1) :
    run (2^a*m-1) (a+b) = u ∧ odds (2^a*m-1) (a+b) = a := by
  obtain ⟨x,y⟩ := climb a m hm
  obtain ⟨z,w⟩ := fall b u
  rw [run_add, odds_add, x, y, eq, Nat.add_sub_cancel, z, w]
  exact ⟨rfl,rfl⟩

-- A complete rise and fall, with both runs maximal.
structure Peak (n u : Nat) : Prop where
  odd : u % 2 = 1
  data : ∃ a b m : Nat, 0 < a ∧ 0 < b ∧ m % 2 = 1 ∧
    n+1 = 2^a*m ∧ 3^a*m = 2^b*u+1

theorem strip (n : Nat) (hn : 0 < n) :
    ∃ a m : Nat, m%2 = 1 ∧ n = 2^a*m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n%2 = 1
    · exact ⟨0,n,h,by simp⟩
    obtain ⟨a,m,hm,e⟩ := ih (n/2) (by omega) (by omega)
    refine ⟨a+1,m,hm,?_⟩
    rw [Nat.pow_succ, Nat.mul_right_comm, ← e]
    omega

theorem next_peak (n : Nat) (ho : n%2 = 1) : ∃ u, Peak n u := by
  obtain ⟨a,m,hm,e⟩ := strip (n+1) (by omega)
  have ha : 0 < a := by
    cases a with
    | zero => simp at e; omega
    | succ => omega
  have hp : 3 ≤ 3^a := Nat.pow_le_pow_right (by decide : 0 < 3) ha
  have hg : 3 ≤ 3^a*m := Nat.le_trans hp (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨b,u,hu,f⟩ := strip (3^a*m-1) (by omega)
  have hb : 0 < b := by
    have hh : 3^a*m%2 = 1 := by rw [Nat.mul_mod, odd_pow, hm]
    cases b with
    | zero => simp at f; omega
    | succ => omega
  exact ⟨u,hu,a,b,m,ha,hb,hm,e,by omega⟩

theorem Peak.follows {n u : Nat} (h : Peak n u) : ∃ t, 0 < t ∧ run n t = u := by
  obtain ⟨a,b,m,ha,hb,hm,e,f⟩ := h.data
  have r := (block a b m u (by omega) f).1
  rw [← e, Nat.add_sub_cancel] at r
  exact ⟨a+b,by omega,r⟩

-- A sequence of complete rises and falls.
inductive Peaks : Nat → Nat → Nat → Prop where
  | nil (n : Nat) : Peaks n 0 n
  | cons {n u v k : Nat} : Peak n u → Peaks u k v → Peaks n (k+1) v

theorem Peaks.follows {n k v : Nat} (p : Peaks n k v) : ∃ t, run n t = v := by
  induction p with
  | nil => exact ⟨0,rfl⟩
  | cons h _ ih =>
    obtain ⟨a,_,e⟩ := h.follows
    obtain ⟨b,f⟩ := ih
    exact ⟨a+b,by rw [run_add,e,f]⟩

theorem of_peaks (h : ∀ n : Nat, 1 < n → n%2 = 1 → ∃ k v, Peaks n k v ∧ v < n) :
    Conjecture := by
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases b : n = 1
    · subst n; exact .one
    by_cases o : n%2 = 1
    · obtain ⟨k,v,p,lt⟩ := h n (by omega) o
      obtain ⟨t,e⟩ := p.follows
      exact rewind n t (ih _ (by omega) (run_pos n t hn))
    apply ReachesOne.back
    rw [step, ite_eq_left (show n%2 = 0 by omega)]
    exact ih _ (by omega) (by omega)

theorem strip_unique (a b m u : Nat) (hm : m%2 = 1) (hu : u%2 = 1)
    (e : 2^a*m = 2^b*u) : a = b ∧ m = u := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp at e; exact ⟨rfl,e⟩
    | succ b => rw [Nat.pow_succ, Nat.mul_right_comm, Nat.pow_zero, Nat.one_mul] at e; omega
  | succ a ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm] at e
    cases b with
    | zero => simp at e; omega
    | succ b =>
      rw [Nat.pow_succ, Nat.mul_right_comm (2^b)] at e
      obtain ⟨rfl,rfl⟩ := ih b (by omega)
      exact ⟨rfl,rfl⟩

theorem Peak.unique {n u v : Nat} (p : Peak n u) (q : Peak n v) : u = v := by
  obtain ⟨a,b,m,_,_,hm,e,f⟩ := p.data
  obtain ⟨c,d,l,_,_,hl,g,h⟩ := q.data
  obtain ⟨rfl,rfl⟩ := strip_unique a c m l hm hl (e.symm.trans g)
  exact (strip_unique b d u v p.odd q.odd (by omega)).2

-- The two-odd, one-even block has affine map (9*n+5)/8.
theorem repeated_peak (x : Nat) (hx : 0 < x) (he : x%2 = 0) : Peak (8*x-5) (9*x-5) := by
  refine ⟨?_,2,1,2*x-1,by decide,by decide,by omega,by omega,by omega⟩
  omega

theorem peak_growth (k m j v : Nat) (hm : 0 < m) (hj : j ≤ k)
    (p : Peaks (8^k*(2*m)-5) j v) : 8^k*(2*m)-5 ≤ v := by
  induction k generalizing m j v with
  | zero =>
    have : j = 0 := by omega
    subst j
    cases p
    exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm _ 8] at p ⊢
    cases p with
    | nil => exact Nat.le_refl _
    | @cons _ u _ j h rest =>
      have hp : 0 < 8^k*(2*m) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
      have he : 8^k*(2*m)%2 = 0 := by rw [← Nat.mul_assoc,Nat.mul_right_comm]; omega
      have e := h.unique (repeated_peak _ hp he)
      rw [e, Nat.mul_left_comm 9, Nat.mul_left_comm 9] at rest
      have r := ih (9*m) j v (by omega) (by omega) rest
      rw [← Nat.mul_left_comm 9 2, ← Nat.mul_left_comm 9] at r
      omega

theorem no_uniform_peaks (k : Nat) :
    ∃ n : Nat, 1 < n ∧ n%2 = 1 ∧ ∀ j ≤ k, ∀ v, Peaks n j v → n ≤ v := by
  have hp : 0 < 8^k := Nat.pow_pos (by decide)
  exact ⟨8^k*(2*4)-5,by omega,by omega,fun j hj v p => peak_growth k 4 j v (by decide) hj p⟩

/-! ## Residue classes mod 2^k: the affine structure and a sieve -/

-- On the class r mod 2^k, the first k steps are an exact affine map.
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

-- Class r mod 2^k drops for every member above r: some t ≤ k has coefficient
-- 3^(odds) < 2^t and does not raise r itself.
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

-- A computable test for `Good`.
def goodB (k r : Nat) : Bool :=
  (List.range (k+1)).any fun t => decide (3^(odds r t) < 2^t) && decide (run r t ≤ r)

theorem goodB_sound (k r : Nat) (h : goodB k r = true) : Good k r := by
  simp only [goodB, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨t, ht, a, b⟩ := h
  exact ⟨t, by omega, a, b⟩

-- Residues mod 2^k that the sieve cannot dispose of.
def survivorsMod (k : Nat) : List Nat :=
  (List.range (2^k)).filter fun r => !goodB k r

-- Checks that every 0 < n < B reaches 1 within T steps.
def hitsWithin : Nat → Nat → Bool
  | n, 0 => n == 1
  | n, T+1 => n == 1 || hitsWithin (step n) T

theorem hitsWithin_sound (n T : Nat) (h : hitsWithin n T = true) : ReachesOne n := by
  induction T generalizing n with
  | zero =>
    simp only [hitsWithin, beq_iff_eq] at h
    subst h; exact .one
  | succ T ih =>
    simp only [hitsWithin, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · subst h; exact .one
    · exact .back (ih _ h)

def smallOK (B T : Nat) : Bool :=
  (List.range B).all fun n => n == 0 || hitsWithin n T

theorem smallOK_sound (B T : Nat) (h : smallOK B T = true) :
    ∀ n, 0 < n → n < B → ReachesOne n := by
  intro n hn hb
  simp only [smallOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at h
  rcases h n hb with h | h
  · omega
  · exact hitsWithin_sound n T h

-- The sieve: only n ≥ 2^k in a surviving residue class need to be handled.
theorem sieve_mod (k T : Nat) (hs : smallOK (2^k) T = true)
    (hard : ∀ n, 2^k ≤ n → n % 2^k ∈ survivorsMod k →
      (∀ m, 0 < m → m < n → ReachesOne m) → ReachesOne n) :
    Conjecture := by
  apply of_descent
  intro n hn ih
  by_cases b : n < 2^k
  · exact smallOK_sound _ _ hs n (by omega) b
  have hk : 0 < 2^k := Nat.pow_pos (by decide)
  by_cases g : goodB k (n % 2^k) = true
  · obtain ⟨t,ht⟩ := good_descends k n (by omega) (goodB_sound _ _ g)
    exact rewind n t (ih _ (run_pos n t (by omega)) ht)
  · apply hard n (by omega) _ ih
    simp only [survivorsMod, List.mem_filter, List.mem_range]
    exact ⟨Nat.mod_lt _ hk, by simpa using g⟩

/-! ## Cycles -/

-- The exact cycle equation: 2^k · run n k = 3^o · n + c with c > 0 once o > 0.
theorem cycle_eq (n k : Nat) :
    ∃ c, 2^k * run n k = 3^(odds n k) * n + c ∧ (0 < odds n k → 0 < c) := by
  induction k generalizing n with
  | zero => exact ⟨0, by simp [run, odds], by simp [odds]⟩
  | succ k ih =>
    obtain ⟨c, e, hc⟩ := ih (step n)
    rw [run, odds, Nat.pow_succ, Nat.mul_right_comm, e]
    by_cases h : n % 2 = 0
    · have s : 2 * step n = n := by unfold step; split <;> omega
      refine ⟨2*c, ?_, ?_⟩
      · rw [h, Nat.zero_add, Nat.right_distrib, Nat.mul_assoc, Nat.mul_comm (step n) 2, s]
        omega
      · rw [h, Nat.zero_add]; intro p; have := hc p; omega
    · have s : 2 * step n = 3*n+1 := by unfold step; split <;> omega
      refine ⟨3^(odds (step n) k) + 2*c, ?_, fun _ => ?_⟩
      · rw [show n % 2 = 1 by omega, Nat.add_comm 1, Nat.pow_succ, Nat.right_distrib,
          Nat.mul_assoc, Nat.mul_comm (step n) 2, s, Nat.left_distrib, Nat.mul_one,
          Nat.mul_assoc]
        omega
      · have := Nat.pow_pos (n := odds (step n) k) (show 0 < 3 by decide); omega

-- In any cycle the odd steps are rare: 3^o < 2^k, i.e. o/k < log 2 / log 3.
theorem cycle_ratio (n k : Nat) (hn : 0 < n) (hk : 0 < k) (cyc : run n k = n) :
    3^(odds n k) < 2^k := by
  obtain ⟨c, e, _⟩ := cycle_eq n k
  rw [cyc] at e
  have le : 3^(odds n k) ≤ 2^k :=
    Nat.le_of_mul_le_mul_right (show 3^(odds n k) * n ≤ 2^k * n by omega) hn
  have ne : 3^(odds n k) ≠ 2^k := by
    intro h
    have a := odd_pow (odds n k)
    rw [h] at a
    obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    rw [Nat.pow_succ] at a
    omega
  omega

/-! ## Concrete sieve, mod 2^10, checked by the kernel -/

theorem small_1024 : smallOK (2^10) 200 = true := by decide +kernel

theorem survivors_10_length : (survivorsMod 10).length = 64 := by decide +kernel

-- Only 64 of the 1024 residue classes mod 2^10 remain.
theorem sieve_10
    (hard : ∀ n, 2^10 ≤ n → n % 2^10 ∈ survivorsMod 10 →
      (∀ m, 0 < m → m < n → ReachesOne m) → ReachesOne n) :
    Conjecture :=
  sieve_mod 10 200 small_1024 hard


/-! ## No short nontrivial cycles

  Multiply the k step equations 2·x_{i+1} = x_i or 3·x_i+1 around a cycle.
  This gives 2^k · (product of odd x_i) = (product of (3·x_i+1)). If every
  x_i ≥ N, then 2^k · N^o ≤ (3N+1)^o. Together with 3^o < 2^k this leaves
  no room for small k. All n < N are checked to reach 1, so every
  element of a nontrivial cycle is ≥ N. -/

def evP (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (if n % 2 = 0 then n else 1) * evP (step n) k

def odP (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (if n % 2 = 0 then 1 else n) * odP (step n) k

def upP (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (if n % 2 = 0 then 1 else 3*n+1) * upP (step n) k

theorem traj (n k : Nat) :
    2^k * run n k * evP n k * odP n k = n * evP n k * upP n k := by
  induction k generalizing n with
  | zero => simp [run, evP, odP, upP]
  | succ k ih =>
    have e := ih (step n)
    simp only [run, evP, odP, upP, Nat.pow_succ]
    by_cases h : n % 2 = 0
    · have s : 2 * step n = n := by unfold step; split <;> omega
      simp only [h, ite_true]
      calc 2^k*2 * run (step n) k * (n * evP (step n) k) * (1 * odP (step n) k)
          = n * (2^k * run (step n) k * evP (step n) k * odP (step n) k) * 2 := by
            simp only [Nat.one_mul]; ac_rfl
        _ = n * (2 * step n) * evP (step n) k * upP (step n) k := by rw [e]; ac_rfl
        _ = _ := by rw [s]; simp only [Nat.one_mul]; ac_rfl
    · have s : 2 * step n = 3*n+1 := by unfold step; split <;> omega
      simp only [h, ite_false]
      calc 2^k*2 * run (step n) k * (1 * evP (step n) k) * (n * odP (step n) k)
          = n * (2^k * run (step n) k * evP (step n) k * odP (step n) k) * 2 := by
            simp only [Nat.one_mul]; ac_rfl
        _ = n * evP (step n) k * (2 * step n) * upP (step n) k := by rw [e]; ac_rfl
        _ = _ := by rw [s]; simp only [Nat.one_mul]; ac_rfl

theorem evP_pos (n k : Nat) (hn : 0 < n) : 0 < evP n k := by
  induction k generalizing n with
  | zero => simp [evP]
  | succ k ih =>
    simp only [evP]
    exact Nat.mul_pos (by split <;> omega) (ih _ (step_pos n hn))

theorem odP_pos (n k : Nat) (hn : 0 < n) : 0 < odP n k := by
  induction k generalizing n with
  | zero => simp [odP]
  | succ k ih =>
    simp only [odP]
    exact Nat.mul_pos (by split <;> omega) (ih _ (step_pos n hn))

theorem up_bound (n k N : Nat) (h : ∀ t, t < k → N ≤ run n t) :
    upP n k * N^(odds n k) ≤ (3*N+1)^(odds n k) * odP n k := by
  induction k generalizing n with
  | zero => simp [upP, odP, odds]
  | succ k ih =>
    have i := ih (step n) (fun t ht => h (t+1) (by omega))
    have hN : N ≤ n := h 0 (by omega)
    simp only [upP, odP, odds]
    by_cases e : n % 2 = 0
    · simp only [e, ite_true, Nat.one_mul, Nat.zero_add]; exact i
    · rw [ite_eq_right e, ite_eq_right e, show n % 2 = 1 by omega]
      have f : (3*n+1) * N ≤ (3*N+1) * n := by
        rw [Nat.right_distrib, Nat.right_distrib, Nat.one_mul, Nat.one_mul, Nat.mul_assoc,
          Nat.mul_assoc, Nat.mul_comm n N]
        omega
      have g := Nat.mul_le_mul f i
      rw [Nat.add_comm 1, Nat.pow_succ, Nat.pow_succ]
      calc (3*n+1) * upP (step n) k * (N^odds (step n) k * N)
          = (3*n+1) * N * (upP (step n) k * N^odds (step n) k) := by ac_rfl
        _ ≤ (3*N+1) * n * ((3*N+1)^odds (step n) k * odP (step n) k) := g
        _ = _ := by ac_rfl

theorem cycle_bound (n k N : Nat) (hn : 0 < n) (cyc : run n k = n)
    (h : ∀ t, t < k → N ≤ run n t) :
    2^k * N^(odds n k) ≤ (3*N+1)^(odds n k) := by
  have t := traj n k
  rw [cyc] at t
  have hE := evP_pos n k hn
  have hO := odP_pos n k hn
  have eq : 2^k * odP n k = upP n k := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hn hE)
    calc n * evP n k * (2^k * odP n k) = 2^k * n * evP n k * odP n k := by ac_rfl
      _ = _ := t
  have b := up_bound n k N h
  rw [← eq] at b
  apply Nat.le_of_mul_le_mul_right _ hO
  calc 2^k * N^(odds n k) * odP n k = 2^k * odP n k * N^(odds n k) := by ac_rfl
    _ ≤ _ := b

theorem run_one (j : Nat) : run 1 j ≤ 2 ∧ run 2 j ≤ 2 := by
  induction j with
  | zero => simp [run]
  | succ j ih => exact ⟨ih.2, ih.1⟩

theorem run_cycle (n k m : Nat) (cyc : run n k = n) : run n (k*m) = n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ, run_add, ih, cyc]

-- A cycle point that ever reaches 1 is 1 or 2.
theorem cycle_trivial (n k t : Nat) (hk : 0 < k) (cyc : run n k = n) (e : run n t = 1) :
    n ≤ 2 := by
  have c := run_cycle n k (t+1) cyc
  have ge : t ≤ k*(t+1) := by
    have := Nat.mul_le_mul_right (t+1) hk; omega
  rw [show k*(t+1) = t + (k*(t+1)-t) by omega, run_add, e] at c
  have := (run_one (k*(t+1)-t)).1
  omega

-- No (k, o) with o ≤ k < K satisfies both necessary cycle conditions.
def noPair (K N : Nat) : Bool :=
  (List.range K).all fun k => (List.range (k+1)).all fun o =>
    !(decide (3^o < 2^k) && decide (2^k * N^o ≤ (3*N+1)^o))

theorem noPair_sound (K N k o : Nat) (h : noPair K N = true) (hk : k < K) (ho : o ≤ k)
    (a : 3^o < 2^k) (b : 2^k * N^o ≤ (3*N+1)^o) : False := by
  simp only [noPair, List.all_eq_true, List.mem_range] at h
  have := h k hk o (by omega)
  simp [a, b] at this

theorem no_cycles_below (K N : Nat) (small : ∀ n, 0 < n → n < N → ReachesOne n)
    (hp : noPair K N = true)
    (n k : Nat) (hn : 0 < n) (hk : 0 < k) (hK : k < K) (cyc : run n k = n) : n ≤ 2 := by
  apply Classical.byContradiction
  intro big
  have hN : ∀ t, t < k → N ≤ run n t := by
    intro t _
    apply Classical.byContradiction
    intro lt
    obtain ⟨s, e⟩ := hits _ (small _ (run_pos n t hn) (by omega))
    rw [← run_add] at e
    exact big (cycle_trivial n k _ hk cyc e)
  exact noPair_sound K N k (odds n k) hp hK (odds_le n k)
    (cycle_ratio n k hn hk cyc) (cycle_bound n k N hn cyc hN)

-- Cheaper certificate for small n: each 1 < n < B drops below n within T steps.
def dropsW (n x : Nat) : Nat → Bool
  | 0 => decide (x < n)
  | T+1 => decide (x < n) || dropsW n (step x) T

theorem dropsW_sound (n x T : Nat) (h : dropsW n x T = true) : ∃ t, run x t < n := by
  induction T generalizing x with
  | zero => simp only [dropsW, decide_eq_true_eq] at h; exact ⟨0, h⟩
  | succ T ih =>
    simp only [dropsW, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨t, ht⟩ := ih _ h
      exact ⟨t+1, ht⟩

def descentOK (B T : Nat) : Bool :=
  (List.range B).all fun n => decide (n ≤ 1) || dropsW n n T

theorem descentOK_sound (B T : Nat) (h : descentOK B T = true) :
    ∀ n, 0 < n → n < B → ReachesOne n := by
  intro n hn hb
  induction n using Nat.strongRecOn with
  | ind n ih =>
    simp only [descentOK, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      decide_eq_true_eq] at h
    rcases h n hb with h1 | h2
    · have : n = 1 := by omega
      subst this; exact .one
    · obtain ⟨t, ht⟩ := dropsW_sound n n T h2
      exact rewind n t (ih _ ht (run_pos n t hn) (by omega))

set_option maxHeartbeats 0 in
theorem small_65536 : descentOK (2^16) 300 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem pairs_485 : noPair 485 (2^16) = true := by decide +kernel

-- Every nontrivial cycle has at least 485 shortcut steps.
theorem no_short_cycles (n k : Nat) (hn : 0 < n) (hk : 0 < k) (hK : k < 485)
    (cyc : run n k = n) : n ≤ 2 :=
  no_cycles_below 485 (2^16) (descentOK_sound _ _ small_65536) pairs_485 n k hn hk hK cyc

/-! ## Splitting the conjecture: no divergence + no nontrivial cycles

  `Mirror.lean` shows that sign-blind arguments (density, light prefixes, sieves)
  also hold for the 3n−1 map, which has a nontrivial cycle. So they can at best
  attack `NoDivergence`. `NoNontrivialCycle` must use the sign of the +1, as
  `cycle_ratio` does. -/

def NoDivergence := ∀ n : Nat, ∃ B, ∀ t, run n t ≤ B

def NoNontrivialCycle := ∀ n k : Nat, 0 < n → 0 < k → run n k = n → n ≤ 2

theorem pigeon (B : Nat) : ∀ f : Nat → Nat, (∀ i, i ≤ B+1 → f i ≤ B) →
    ∃ i j, i < j ∧ j ≤ B+1 ∧ f i = f j := by
  induction B with
  | zero => intro f h; exact ⟨0, 1, by omega, by omega, by have := h 0; have := h 1; omega⟩
  | succ B ih =>
    intro f h
    by_cases hit : ∃ i, i < B+2 ∧ f i = f (B+2)
    · obtain ⟨i, hi, e⟩ := hit
      exact ⟨i, B+2, hi, by omega, e⟩
    have miss : ∀ i, i < B+2 → f i ≠ f (B+2) := fun i hi e => hit ⟨i, hi, e⟩
    by_cases top : f (B+2) = B+1
    · obtain ⟨i, j, a, b, c⟩ := ih f (fun i hi => by
        have := h i (by omega); have := miss i (by omega); omega)
      exact ⟨i, j, a, by omega, c⟩
    · have ht := h (B+2) (by omega)
      let g := fun i => if f i = B+1 then f (B+2) else f i
      obtain ⟨i, j, a, b, c⟩ := ih g (fun i hi => by
        have := h i (by omega); simp only [g]; split <;> omega)
      refine ⟨i, j, a, by omega, ?_⟩
      have mi := miss i (by omega)
      have mj := miss j (by omega)
      simp only [g] at c
      split at c <;> split at c <;> omega

-- Prefix maximum of an orbit.
def pmax (n : Nat) : Nat → Nat
  | 0 => n
  | t+1 => max (pmax n t) (run n (t+1))

theorem pmax_ge (n t i : Nat) (h : i ≤ t) : run n i ≤ pmax n t := by
  induction t with
  | zero => have : i = 0 := by omega
            subst this; simp [run, pmax]
  | succ t ih =>
    simp only [pmax]
    by_cases e : i = t+1
    · subst e; omega
    · have := ih (by omega); omega

theorem conjecture_iff_split : Conjecture ↔ NoDivergence ∧ NoNontrivialCycle := by
  constructor
  · intro h
    refine ⟨fun n => ?_, fun n k hn hk cyc => ?_⟩
    · by_cases z : n = 0
      · subst z
        refine ⟨0, fun t => ?_⟩
        have : ∀ t, run 0 t = 0 := by
          intro t; induction t with
          | zero => rfl
          | succ t ih => rw [run, show step 0 = 0 by decide]; exact ih
        rw [this]; exact Nat.le_refl _
      obtain ⟨t0, e⟩ := hits n (h n (by omega))
      refine ⟨pmax n t0 + 2, fun t => ?_⟩
      by_cases ht : t ≤ t0
      · have := pmax_ge n t0 t ht; omega
      · rw [show t = t0 + (t - t0) by omega, run_add, e]
        have := (run_one (t - t0)).1; omega
    · obtain ⟨t, e⟩ := hits n (h n hn)
      exact cycle_trivial n k t hk cyc e
  · intro ⟨nd, nc⟩ n hn
    obtain ⟨B, hB⟩ := nd n
    obtain ⟨i, j, a, _, c⟩ := pigeon B (fun t => run n t) (fun t _ => hB t)
    have cyc : run (run n i) (j - i) = run n i := by
      rw [← run_add, show i + (j - i) = j by omega]; exact c.symm
    have small := nc _ (j - i) (run_pos n i hn) (by omega) cyc
    apply rewind n i
    have p := run_pos n i hn
    rcases (show run n i = 1 ∨ run n i = 2 by omega) with e | e
    · rw [e]; exact .one
    · rw [e]; exact .back .one

/-! ## Sharp no-descent bound

  If n has not dropped below itself within t steps, then 2^t · n^o ≤ (3n+1)^o,
  where o is the number of odd steps. So the odd fraction is at least
  log 2 / log (3 + 1/n). This sharpens the 3/5 threshold of `drop`, which is
  enough for every n ≥ 8, to the optimal one for each n. -/

theorem no_drop_bound (n t : Nat) (hn : 0 < n) (h : ∀ s, s ≤ t → n ≤ run n s) :
    2^t * n^(odds n t) ≤ (3*n+1)^(odds n t) := by
  have tr := traj n t
  have hE := evP_pos n t hn
  have hO := odP_pos n t hn
  have hR := h t (Nat.le_refl t)
  have b := up_bound n t n (fun s hs => h s (by omega))
  have le1 : n * evP n t * (2^t * odP n t) ≤ n * evP n t * upP n t := by
    calc n * evP n t * (2^t * odP n t) = 2^t * n * evP n t * odP n t := by ac_rfl
      _ ≤ 2^t * run n t * evP n t * odP n t := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul_left _ hR
      _ = _ := tr
  have le2 := Nat.le_of_mul_le_mul_left le1 (Nat.mul_pos hn hE)
  apply Nat.le_of_mul_le_mul_right _ hO
  calc 2^t * n^(odds n t) * odP n t = 2^t * odP n t * n^(odds n t) := by ac_rfl
    _ ≤ upP n t * n^(odds n t) := Nat.mul_le_mul_right _ le2
    _ ≤ _ := b

end Collatz
