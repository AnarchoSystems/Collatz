import obstructions.transport.ThreeWindows

/-!
Weight the complete set of higher-bit extensions. At t = 2560n,
blocks of 16^n starts have at most three flags on average.
-/
namespace Collatz.Tilt
open ThreeWindows TopBit Boundaries

def bet (s x : Nat) := 19^(s-odds x s)*21^odds x s

theorem increment (s x : Nat) :
    bet (s+1) x + bet (s+1) (x+2^s) = 40*bet s x := by
  unfold bet
  rw [Horizon.flip,odds_add,odds,odds,Nat.add_zero]
  have h := odds_le x s
  have a : s+1-odds x s=s-odds x s+1 := by omega
  rcases (show run x s%2=0 ∨ run x s%2=1 by omega) with e|e <;>
    rw [e] <;> simp only [Nat.sub_zero,Nat.sub_self,Nat.add_zero,Nat.add_sub_add_right,a,
      Nat.pow_succ] <;> grind

theorem capital (s a : Nat) : total (bet s) a (2^s) = 40^s := by
  induction s with
  | zero => simp [total,bet,odds]
  | succ s ih =>
    have w (m : Nat) : total (bet (s+1)) a m + total (bet (s+1)) (a+2^s) m =
        40*total (bet s) a m := by
      induction m with
      | zero => simp [total]
      | succ m hm =>
        have u := increment s (a+m)
        rw [Nat.add_right_comm a] at u
        simp only [total]
        omega
    rw [Nat.pow_succ,Nat.mul_two,split_total,w,ih,Nat.pow_succ']

theorem mono (s x i : Nat) (h : i ≤ odds x s) : 19^(s-i)*21^i ≤ bet s x := by
  have a : s-i=s-odds x s+(odds x s-i) := by have := odds_le x s; omega
  have b := Nat.pow_le_pow_left (by decide : 19 ≤ 21) (odds x s-i)
  rw [a,Nat.pow_add,Nat.mul_assoc]
  unfold bet
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.mul_le_mul_right _ b) (by rw [← Nat.pow_add,Nat.sub_add_cancel h]; exact Nat.le_refl _)

theorem jackpot (n x : Nat) (h : 21*(2560*n) ≤ 40*odds x (2560*n)) :
    20^n*20^(2560*n) ≤ bet (2560*n) x := by
  refine Nat.le_trans ?_ (mono _ _ (1344*n) (by omega))
  rw [show 2560*n-1344*n=1216*n by omega,Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,
    ← Nat.mul_pow,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide +kernel) _


theorem split_bet (x k s : Nat) :
    bet (k+s) x = bet k x * bet s (run x k) := by
  unfold bet
  rw [odds_add,show k+s-(odds x k+odds (run x k) s) =
      k-odds x k+(s-odds (run x k) s) by
        have := odds_le x k; have := odds_le (run x k) s; omega,
    Nat.pow_add,Nat.pow_add]
  ac_rfl

theorem uniform (s a b h : Nat) (o : b%2=1) (l : s≤h) :
    total (fun j => bet s (a+b*j)) 0 (2^h) = 2^h*20^s := by
  have p : Period (bet s) (2^h) := by
    intro x
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    unfold bet
    rw [Nat.pow_add,Horizon.shift_odds]
  rw [stride _ _ _ _ p o]
  suffices ∀ z, total (bet s) z (2^h) = 2^h*20^s from this 0
  clear p
  induction l with
  | refl =>
    intro z
    rw [capital,← Nat.mul_pow]
  | step l ih =>
    intro z
    rw [Nat.pow_succ,Nat.mul_two,split_total,ih,ih,Nat.add_mul]

theorem conditional (k s h x : Nat) (l : k≤s) (p : s≤h) :
    total (fun j => bet s (x+2^k*j)) 0 (2^h) = bet k x * (2^h*20^(s-k)) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  have a (j) : bet k (x+2^k*j)=bet k x := by unfold bet; rw [Horizon.shift_odds]
  simp only [show ∀ j, bet (k+r) (x+2^k*j) =
    bet k x*bet r (run x k+3^odds x k*j) by intro j; rw [split_bet,a,affine]]
  rw [sum_scale,uniform _ _ _ _ (odd_pow _) (by omega),Nat.add_sub_cancel_left]

def hot (s x : Nat) := if 21*s ≤ 40*odds x s then 1 else 0
def flag (t x : Nat) := if t^2 ≤ ThreeWindows.charge t x then 1 else 0
def lifts (k h x : Nat) (f : Nat → Nat) := total (fun j => f (x+2^k*j)) 0 (2^h)

theorem tail (n m h x : Nat) (l : n ≤ m) (p : 2560*m≤h) :
    16^n*lifts (4*n) h x (hot (2560*m)) ≤ 2^h := by
  let s := 2560*m
  let k := 4*n
  have r : k≤s := by unfold k s; omega
  have a (j : Nat) : 20^m*20^s*hot s (x+2^k*j) ≤ bet s (x+2^k*j) := by
    unfold hot
    split
    · rw [Nat.mul_one]; exact jackpot m _ (by assumption)
    · simp
  have w := sum_mono 0 (2^h) a
  rw [sum_scale,conditional _ _ _ _ r p] at w
  have b : bet k x ≤ 21^k := by
    unfold bet
    refine Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 19≤21) _)) ?_
    rw [← Nat.pow_add,Nat.sub_add_cancel (odds_le x k)]
    exact Nat.le_refl _
  have g : 16^n * bet k x ≤ 20^m*20^k := by
    refine Nat.le_trans (Nat.mul_le_mul_left _ b) ?_
    unfold k
    rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<20) l))
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (by decide : 0<20) (n:=m))
    (Nat.pow_pos (by decide : 0<20) (n:=s)))
  rw [Nat.mul_left_comm _ (16^n)]
  refine Nat.le_trans (Nat.mul_le_mul_left _ w) ?_
  rw [← Nat.mul_assoc]
  refine Nat.le_trans (Nat.mul_le_mul_right _ g) (Nat.le_of_eq ?_)
  rw [Nat.mul_comm (2^h),← Nat.mul_assoc, Nat.mul_assoc (20^m) (20^k),
    ← Nat.pow_add,Nat.add_sub_of_le r]


theorem union (t x : Nat) (p : 0<t) :
    flag t x ≤ hot t x + hot (2*t) x + hot (4*t) x := by
  have z (s : Nat) (e : hot s x = 0) : Persistence.overlap (s*2) x=0 := by
    have a : Persistence.excess s x=0 := by
      unfold hot at e
      unfold Persistence.excess
      split at e <;> omega
    simp [Persistence.overlap,Persistence.score,a]
  unfold flag
  split
  · rename_i h
    apply Nat.le_of_not_gt
    intro w
    unfold ThreeWindows.charge at h
    rw [z t (by omega),z (2*t) (by omega),z (4*t) (by omega)] at h
    have := Nat.pow_pos p (n:=2)
    omega
  · omega

/-- Uniform in the prescribed low bits, including the all-odd prefix. -/
theorem column (n m h x : Nat) (p : 0<n) (l : n ≤ m) (b : 10240*m ≤ h) :
    16^n*lifts (4*n) h x (flag (2560*m)) ≤ 3*2^h := by
  have a := sum_mono 0 (2^h) (fun j => union (2560*m) (x+2^(4*n)*j) (by omega))
  rw [sum_plus,sum_plus] at a
  refine Nat.le_trans (Nat.mul_le_mul_left _ a) ?_
  rw [Nat.mul_add,Nat.mul_add,show 2*(2560*m)=2560*(2*m) by omega,
    show 4*(2560*m)=2560*(4*m) by omega]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (tail n m h x l (by omega))
    (tail n (2*m) h x (by omega) (by omega))) (tail n (4*m) h x (by omega) (by omega))) (by omega)

def block (n m j : Nat) :=
  total (fun x => flag (2560*m) (x+2^(4*n)*j)) 1 (2^(4*n))

theorem average (n m h : Nat) (p : 0<n) (l : n ≤ m) (b : 10240*m ≤ h) :
    total (block n m) 0 (2^h) ≤ 3*2^h := by
  have a := sum_mono 1 (2^(4*n)) (fun x => column n m h x p l b)
  rw [sum_scale,sum_constant,Nat.pow_mul 2 4 n] at a
  have z := Nat.le_of_mul_le_mul_left a (Nat.pow_pos (by decide : 0<16))
  have w (i : Nat) : total (block n m) 0 i =
      total (fun x => total (fun j => flag (2560*m) (x+2^(4*n)*j)) 0 i) 1 (2^(4*n)) := by
    induction i with
    | zero => simp [total,sum_constant]
    | succ i ih =>
      simp only [total.eq_2,Nat.zero_add]
      rw [ih,sum_plus]
      rfl
  rw [← Nat.pow_mul] at z
  rw [w]
  exact z

theorem first (n m : Nat) : block n m 0 = (flagged n (2560*m)).length := by
  have w (i : Nat) : total (flag (2560*m)) 1 i =
      ((List.range (i+1)).filter (fun x => decide (0<x ∧ (2560*m)^2 ≤ ThreeWindows.charge (2560*m) x))).length := by
    induction i with
    | zero => simp [total]
    | succ i ih =>
      rw [total,ih,List.range_succ (n := i+1),List.filter_append,List.length_append,Nat.add_comm 1 i]
      by_cases h : (2560*m)^2 ≤ ThreeWindows.charge (2560*m) (i+1) <;> simp [flag,h]
  simpa only [block,Nat.mul_zero,Nat.add_zero,flagged] using w (2^(4*n))


/-- Only the block starting at 1 needs this comparison. -/
def Transfer := ∀ L : Nat, ∃ n ≥ L, ∃ m ≥ n, ∃ h ≥ 10240*m,
  2^h * block n m 0 ≤ total (block n m) 0 (2^h) + 2^h*4^n

theorem of_transfer (h : Transfer) : Conjecture := by
  apply three_iff.mpr
  intro C L
  obtain ⟨n,l,m,p,d,q,w⟩ := h (L+4*C+1)
  have a : block n m 0 ≤ 3+4^n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=d))
    rw [Nat.mul_add,Nat.mul_comm (2^d) 3]
    exact Nat.le_trans w (Nat.add_le_add_right (average n m d (by omega) p q) _)
  refine ⟨n,by omega,2560*m,by omega,?_⟩
  rw [← first]
  have z : 3+4^n ≤ 4*4^n := by have := Nat.pow_pos (by decide : 0<4) (n:=n); omega
  refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C (Nat.le_trans a z)) ?_
  rw [← Nat.mul_assoc]
  have u : C*4<2^n := Nat.lt_trans (by omega : C*4<n) Nat.lt_two_pow_self
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right u (Nat.pow_pos (by decide : 0<4)))
    (by rw [← Nat.mul_pow]; exact Nat.le_refl _)

end Collatz.Tilt
