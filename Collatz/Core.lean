import Std

namespace Collatz

-- Combine an odd step with its mandatory halving.
def step (n : Nat) := if n % 2 = 0 then n / 2 else (3*n+1)/2

inductive ReachesOne : Nat → Prop where
  | one : ReachesOne 1
  | back {n} : ReachesOne (step n) → ReachesOne n

-- Attempt 1. Strong induction leaves only the 3 mod 4 case.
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

-- Attempt 2. Can a fixed number of steps always suffice for descent?
def run (n : Nat) : Nat → Nat
  | 0 => n
  | t+1 => run (step n) t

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

end Collatz

namespace Collatz

/- A weighted count of starts that have not yet descended.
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

end Collatz

namespace Collatz

def odds (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => n % 2 + odds (step n) k

theorem odds_le (n k : Nat) : odds n k ≤ k := by
  induction k generalizing n with
  | zero => simp [odds]
  | succ k ih => rw [odds]; specialize ih (step n); omega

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

theorem small (n : Nat) (hn : 0 < n) (h : n < 8) : ReachesOne n := by
  have c : ∀ i : Fin 8, 0 < i.val → run i.val 12 = 1 ∨ run i.val 13 = 1 := by decide
  rcases c ⟨n,h⟩ hn with e | e
  · exact rewind n 12 (e.symm ▸ ReachesOne.one)
  · exact rewind n 13 (e.symm ▸ ReachesOne.one)

def Conjecture := ∀ n : Nat, 0 < n → ReachesOne n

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

end Collatz

namespace Collatz

theorem run_add (n a b : Nat) : run n (a+b) = run (run n a) b := by
  induction a generalizing n with
  | zero => simp [run]
  | succ a ih => rw [Nat.succ_add, run, ih]; rfl

theorem odds_add (n a b : Nat) :
    odds n (a+b) = odds n a + odds (run n a) b := by
  induction a generalizing n with
  | zero => simp [odds, run]
  | succ a ih => rw [Nat.succ_add, odds, ih, odds, run, Nat.add_assoc]

theorem hits (n : Nat) (h : ReachesOne n) : ∃ t, run n t = 1 := by
  induction h with
  | one => exact ⟨0,rfl⟩
  | back _ ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨t+1,ht⟩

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

theorem parity_criterion : Conjecture ↔
    ∀ n : Nat, 8 ≤ n → ∃ q, 0 < q ∧ odds n (5*q) ≤ 3*q :=
  ⟨fun h n hn => light_of_hits n (h n (by omega)), of_light⟩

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

end Collatz

namespace Collatz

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

theorem odd_pow (a : Nat) : 3^a%2 = 1 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Nat.pow_succ]; omega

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

end Collatz
