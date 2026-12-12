import obstructions.density.Compression

/-!
Large repeated pairs can still have a long wait after the observation time.
The gap between odd counts has zero mean increment over the two next bits.
-/
namespace Collatz.Delay
open Compression Horizon Boundaries

def gain (D k x : Nat) := odds x k - (odds (x+1) k + D)

theorem double (D k x : Nat) :
    2*gain D k x ≤ gain D (k+1) x + gain D (k+1) (x+2^k) := by
  unfold gain
  rw [Nat.add_right_comm x (2^k),Horizon.flip,Horizon.flip,odds_add,odds_add (x+1),
    odds.eq_2 (run x k),odds.eq_2 (run (x+1) k)]
  simp only [odds]
  omega

theorem extreme (k : Nat) :
    odds (2^k-1) k = k ∧ odds (2^k) k = 0 := by
  have a (n x : Nat) (p : 0<x) : odds (2^n*x-1) n = n := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      have u := Nat.mul_pos (Nat.pow_pos (by decide : 0<2) (n:=n)) p
      rw [odds,Nat.pow_succ,Nat.mul_right_comm,
        show (2^n*x*2-1)%2=1 by omega,
        show step (2^n*x*2-1) = 2^n*(x*3)-1 by
          unfold step; rw [← Nat.mul_assoc]; split <;> omega,
        ih _ (by omega)]
      omega
  have b : odds 0 k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [odds,show step 0=0 by rfl,ih]
  have u := shift_odds 0 k 1
  simp at u
  exact ⟨by simpa using a k 1 (by decide),u.trans b⟩

theorem reserve (D n : Nat) :
    2^n ≤ total (gain D (D+1+n)) 0 (2^(D+1+n)) := by
  induction n with
  | zero =>
    let k := D+1
    have p : 0 < 2^k := Nat.pow_pos (by decide)
    have h (m : Nat) : gain D k m ≤ total (gain D k) 0 (m+1) := by
      rw [total,Nat.zero_add]
      omega
    have w := h (2^k-1)
    rw [Nat.sub_add_cancel p] at w
    refine Nat.le_trans ?_ w
    unfold gain
    rw [Nat.sub_add_cancel p,(extreme k).1,(extreme k).2]
    simp [k]
  | succ n ih =>
    let k := D+1+n
    have a (m : Nat) : 2*total (gain D k) 0 m ≤
        total (gain D (k+1)) 0 m + total (gain D (k+1)) (2^k) m := by
      induction m with
      | zero => simp [total]
      | succ m hm =>
        have w := double D k m
        rw [Nat.add_comm m] at w
        simp only [total,Nat.zero_add]
        omega
    change 2^(n+1) ≤ total (gain D (k+1)) 0 (2^(k+1))
    rw [Nat.pow_succ 2 k,Nat.mul_two,split_total,Nat.zero_add,Nat.pow_succ,Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 ih) (a _)


def high (D k x : Nat) := if 2^k ≤ 2*x ∧ odds (x+1) k + D ≤ odds x k then 1 else 0

theorem many (D k : Nat) (l : D+2 ≤ k) :
    2^k ≤ 2^(D+2)*(k*total (high D k) 0 (2^k)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  let t := D+1+n
  have a (x : Nat) : gain D t x ≤ (t+1)*high D (t+1) (2^t+x) := by
    have := odds_le x t
    unfold high gain
    rw [Nat.add_comm (2^t) x,Nat.add_right_comm x (2^t),Horizon.flip,Horizon.flip,Nat.pow_succ]
    split <;> omega
  have b (m : Nat) : total (gain D t) 0 m ≤ (t+1)*total (high D (t+1)) (2^t) m := by
    induction m with
    | zero => simp [total]
    | succ m ih =>
      rw [total,total,Nat.zero_add,Nat.mul_add]
      exact Nat.add_le_add ih (a m)
  rw [Nat.pow_add 2 (D+2) n]
  apply Nat.mul_le_mul_left
  rw [← Nat.pow_add,show D+2+n=t+1 by unfold t; omega,Nat.pow_succ 2 t,Nat.mul_two,split_total,Nat.zero_add]
  exact Nat.le_trans (reserve D n) (Nat.le_trans (b _) (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))

theorem room (n : Nat) (p : 0<n) (k := 65536*n) (hk : k=65536*n := by rfl) :
    2^(4*n+2)*k*(12*(k+1)^2) < 2^(k/256) := by
  have a : k+1 ≤ 2^(17+n) := by
    rw [Nat.pow_add]
    have := Nat.lt_two_pow_self (n:=n)
    change k+1 ≤ 131072*2^n
    omega
  have w := Nat.mul_le_mul (Nat.mul_le_mul_left (2^(4*n+2)) (Nat.le_trans (Nat.le_succ k) a))
    (Nat.mul_le_mul (by decide : 12 ≤ 2^4) (Nat.pow_le_pow_left a 2))
  rw [← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add] at w
  exact Nat.lt_of_le_of_lt w (Nat.pow_lt_pow_right (by decide) (by omega))

theorem frequent (n : Nat) (p : 0<n) (k := 65536*n) (hk : k=65536*n := by rfl) :
    ∃ xs, Repeated (high (4*n) k) k (2^(k/256)) xs := by
  apply Classical.byContradiction
  intro no
  have h := rare _ (by intro x; unfold high; split <;> decide) k no
  have a := Nat.mul_le_mul_left (2^(k/256)) (many (4*n) k (by omega))
  rw [← Nat.mul_assoc (2^(4*n+2)), Nat.mul_left_comm] at a
  have w := Nat.le_trans a (Nat.mul_le_mul_left _ h)
  rw [← Nat.mul_assoc 12,← Nat.mul_assoc] at w
  exact Nat.not_lt_of_ge w (Nat.mul_lt_mul_of_pos_right (room n p k hk) (Nat.pow_pos (by decide)))


theorem err_bound (x k : Nat) : errAt x k ≤ 2^k*3^(odds x k) := by
  induction k with
  | zero => simp [errAt]
  | succ k ih =>
    rw [errAt,odds_add,odds,odds,Nat.add_zero (run x k%2),Nat.pow_add 3,Nat.pow_succ 2 k]
    split
    · rename_i h
      rw [h,Nat.pow_zero,Nat.mul_one,Nat.mul_right_comm]
      have := Nat.le_mul_of_pos_right (2^k) (show 0<3^odds x k from Nat.pow_pos (by decide))
      omega
    · rw [show run x k%2=1 by omega,Nat.pow_one,Nat.mul_right_comm,← Nat.mul_assoc]
      omega

theorem upper (x k : Nat) (a : x ≤ 2^k) :
    run x k+1 ≤ 3*3^(odds x k) := by
  have p : 0<2^k := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_left _ p
  rw [exact_run,← Nat.mul_assoc,Nat.mul_right_comm (2^k)]
  have w := Nat.mul_le_mul_right (3^odds x k) (show x+1 ≤ 2^k*2 by omega)
  rw [Nat.mul_right_comm,Nat.mul_comm (x+1)] at w
  have := err_bound x k
  omega

theorem lower (x k : Nat) (a : 2^k ≤ 2*x) :
    3^odds x k ≤ 2*(run x k+1) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^k from Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm,exact_run,Nat.mul_comm (2^k)]
  have b := Nat.mul_le_mul_left (3^odds x k) (show 2^k ≤ (x+1)*2 by omega)
  rw [← Nat.mul_assoc] at b
  omega

theorem stretch (x t : Nat) : run x t+1 ≤ 2^t*(x+1) := by
  induction t generalizing x with
  | zero => simp [run]
  | succ t ih =>
    rw [run,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (ih _) (Nat.mul_le_mul_left _ (by unfold step; split <;> omega))

theorem ratio {a b n : Nat} (h : joins a b n = true) :
    a+1 ≤ 4^n*(b+1) := by
  simp only [joins,List.any_eq_true,List.mem_range,beq_iff_eq] at h
  obtain ⟨i,u,j,v,e⟩ := h
  have p := Forest.input_bound a i
  have q : 0<2^i := Nat.pow_pos (by decide)
  rw [e] at p
  have f : a+1 ≤ 2^i*(run b j+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  rw [show (4:Nat)^n=2^n*2^n by rw [← Nat.mul_pow],Nat.mul_assoc]
  exact Nat.le_trans f (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega : i ≤ n))
    (Nat.le_trans (stretch b j) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (by omega : j ≤ n)))))


theorem apart {x k n : Nat} (p : 0<n) (a : x<2^k) (b : high (4*n) k x = 1) :
    joins (run x k) (run (x+1) k) n = false := by
  unfold high at b
  split at b
  · rename_i h
    apply Bool.eq_false_iff.mpr
    intro m
    have r := ratio m
    have z := Nat.le_trans (lower x k h.1)
      (Nat.mul_le_mul_left 2 (Nat.le_trans r (Nat.mul_le_mul_left _ (upper _ k a))))
    have l : 6*4^n < 3^(4*n) := by
      have u := Nat.pow_le_pow_right (by decide : 0<7) p
      have w : 6*4^n < 7^n*4^n := Nat.mul_lt_mul_of_pos_right (by rw [Nat.pow_one] at u; omega) (Nat.pow_pos (by decide))
      rw [← Nat.mul_pow] at w
      rw [Nat.pow_mul]
      exact Nat.lt_of_lt_of_le w (Nat.pow_le_pow_left (by decide) _)
    have w := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<3) h.2) z
    rw [Nat.pow_add,Nat.mul_comm (3^odds (x+1) k)] at w
    have e : 3^(4*n)*3^odds (x+1) k ≤ 6*4^n*3^odds (x+1) k := by
      refine Nat.le_trans w (Nat.le_of_eq ?_)
      rw [show (6:Nat)=2*3 by decide]
      ac_rfl
    exact Nat.not_lt_of_ge e (Nat.mul_lt_mul_of_pos_right l (Nat.pow_pos (by decide)))
  · contradiction

/-- Heavy repetition alone cannot guarantee a meeting within k/65536 extra steps. -/
theorem delayed (n : Nat) (p : 0<n) :
    let k := 65536*n
    ∃ xs, Packet k (2^(k/256)) xs ∧
      ∀ x ∈ xs, joins (run x k) (run (x+1) k) n = false := by
  obtain ⟨xs,d,l,g,s⟩ := frequent n p
  refine ⟨xs,⟨d,l,?_,s⟩,?_⟩
  · intro x hx
    obtain ⟨hi,lo,a,b,_⟩ := g x hx
    exact ⟨lo,hi,a,b⟩
  · intro x hx
    exact apart p (g x hx).1 (g x hx).2.2.2.2

end Collatz.Delay
