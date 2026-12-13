import Collatz.ABC
import Collatz.Factors
import Collatz.NearBudget

namespace Collatz.Factors

theorem rotated {n t h a b : Nat} (fresh : Fresh n t) (ret : run n t=n)
    (pt : 0<t) (rate : 3^a≤2^(a+b)) (i : Nat) (low : run n i<2^h) :
    Many n (h+b) (min t (a+b+1)) := by
  have rot : run (run n i) t = run n i := by
    rw [← run_add,Nat.add_comm,run_add,ret]
  have fr : Fresh (run n i) t := by
    intro j k l u
    rw [← run_add,← run_add,Nat.add_comm i j,Nat.add_comm i k]
    exact cycle_sep n t pt ret j k i (fresh j k l u)
  obtain ⟨f,w⟩ := cycle fr rot low rate
  refine ⟨fun j => i+f j,fun j k l u => ?_⟩
  simpa only [run_add] using w j k l u

/-- A low word count forces a very small power gap. -/
theorem deficit {n t m d : Nat} (pn : 0<n)
    (ret : run n t=n) (floor : ∀ i, m≤run n i)
    (gap : 3^odds n t+d=2^t) : 3*m*d ≤ t*2^t := by
  have q := NearBudget.budget n t m pn (fun i _ => floor i)
  rw [ret,Nat.sub_self,Nat.mul_zero,Nat.add_zero,← gap,Nat.mul_add, gap] at q
  exact Nat.le_trans (Nat.le_of_add_le_add_left q) (Nat.mul_le_mul_right _ (odds_le n t))

theorem min_power {n t m B q : Nat} (abc : Diophantine.ABC q B)
    (pn : 0<n) (pt : 0<t) (ret : run n t=n) (floor : ∀ i, m≤run n i) :
    m^(q+1) ≤ B*(6*t)^(q+1)*2^t := by
  have less := cycle_ratio n t pn pt ret
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt less)
  have pd : 0<d := by omega
  have g : m*d≤t*2^t := Nat.le_trans
    (Nat.mul_le_mul_right d (by omega)) (deficit pn ret floor e.symm)
  have h := Diophantine.powers (a:=odds n t) (t:=t) (U:=1) abc
    (by decide : 0<1) pd (by simpa using e.symm)
  simp only [Nat.mul_one] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.two_pow_pos t) : 0<(2^t)^q)
  apply Nat.le_trans (Nat.mul_le_mul_right _ h)
  rw [Nat.mul_assoc B,← Nat.mul_pow,show 6*d*m=6*(m*d) by ac_rfl]
  apply Nat.le_trans (Nat.mul_le_mul_left B
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 6 g) (q+1)))
  rw [← Nat.mul_assoc 6,Nat.mul_pow (6*t),show (2^t)^(q+1)=(2^t)^q*2^t by rw [Nat.pow_succ]]
  exact Nat.le_of_eq (by ac_rfl)

private theorem absorb (q : Nat) (l : 16≤q) : 1620*(q+1)≤2^q := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  induction j with
  | zero => decide
  | succ j ih => rw [← Nat.add_assoc,Nat.pow_succ]; omega

/-- At one explicit scale the number of blocks must exceed twice their
length. The threshold is conditional on the supplied abc constant. -/
theorem long_cycle {n t B : Nat} (abc : Diophantine.ABC 9 B)
    (pn : 0<n) (fresh : Fresh n t) (ret : run n t=n)
    (large : 270*(B.log2+30) ≤ t) :
    Many n (130*(t/270)) (270*(t/270)) := by
  let q := t/270
  have pt : 0<t := by omega
  have low : ∃ i, run n i < 2^(30*q) := by
    apply Classical.byContradiction
    intro no
    have m := min_power abc pn pt ret
      (fun i => Nat.le_of_not_gt (fun l => no ⟨i,l⟩))
    change (2^(30*q))^10 ≤ B*(6*t)^10*2^t at m
    have ht : 6*t≤2^q := Nat.le_trans (by unfold q; omega) (absorb q (by unfold q; omega))
    have ub := Nat.le_trans m (Nat.mul_le_mul_right (2^t)
      (Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_log2_self (n:=B))) (Nat.pow_le_pow_left ht 10)))
    rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add] at ub
    exact Nat.not_le_of_lt (Nat.pow_lt_pow_right (by decide : 1<2)
      (by unfold q; omega : B.log2+1+q*10+t < 30*q*10)) ub
  obtain ⟨i,v⟩ := low
  obtain ⟨f,w⟩ := rotated fresh ret pt (concrete (10*q)) i v
  rw [show 30*q+10*(10*q)=130*(t/270) by unfold q; omega] at w
  exact ⟨f,fun a b l u => w a b l (by unfold q; omega)⟩

/-- A prefix whose nominal multiplier is strictly below 2^(-d). -/
def Drop (x t d : Nat) := ∃ s<t, 3^odds x s*2^d < 2^s

theorem floor_of_no_drop {x t d h : Nat} (pt : 0<t) (ret : run x t=x)
    (big : 2^(h+d)≤x) (no : ¬ Drop x t d) : ∀ i, 2^h≤run x i := by
  intro i
  have v : run x i=run x (i%t) := by
    conv => lhs; arg 2; rw [← Nat.div_add_mod i t]
    rw [run_add,run_cycle _ _ _ ret]
  rw [v]
  let s := i%t
  have p : 2^s≤3^odds x s*2^d := Nat.le_of_not_gt (fun l => no ⟨s,Nat.mod_lt _ pt,l⟩)
  obtain ⟨c,e,_⟩ := cycle_eq x s
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos s)
  apply Nat.le_trans (Nat.mul_le_mul_right _ p)
  rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_comm d]
  exact Nat.le_trans (Nat.mul_le_mul_left _ big) (by rw [e]; omega)

/-- A phase with no steep drop has a unique short word among all other
such phases, under a size hypothesis on the gap. -/
theorem short_of_gap {x t d h D : Nat} (px : 0<x) (pt : 0<t)
    (ret : run x t=x) (gap : 3^odds x t+D=2^t)
    (room : t*2^t < 3*2^h*D) (no : ¬ Drop x t d) : x<2^(h+d) := by
  apply Nat.lt_of_not_ge
  intro big
  exact Nat.not_le_of_lt room (deficit px ret (floor_of_no_drop pt ret big no) gap)

theorem short_of_abc {x t d h q B : Nat} (abc : Diophantine.ABC q B)
    (px : 0<x) (pt : 0<t) (ret : run x t=x)
    (room : B*(6*t)^(q+1)*2^t < (2^h)^(q+1))
    (no : ¬ Drop x t d) : x<2^(h+d) := by
  apply Nat.lt_of_not_ge
  intro big
  exact Nat.not_le_of_lt room (min_power abc px pt ret (floor_of_no_drop pt ret big no))

theorem collision {n t d h q B i j : Nat} (abc : Diophantine.ABC q B)
    (pn : 0<n) (fresh : Fresh n t) (ret : run n t=n)
    (room : B*(6*t)^(q+1)*2^t < (2^h)^(q+1)) (l : i<j) (u : j<t)
    (e : block (run n i) (h+d) = block (run n j) (h+d)) :
    Drop (run n i) t d ∨ Drop (run n j) t d := by
  have rot (a : Nat) : run (run n a) t=run n a := by
    rw [← run_add,Nat.add_comm,run_add,ret]
  have low (a : Nat) := short_of_abc (d:=d) abc (run_pos n a pn) (by omega : 0<t) (rot a) room
  by_cases f : Drop (run n i) t d
  · exact Or.inl f
  apply Or.inr
  apply Classical.byContradiction
  intro g
  exact distinct (low i f) (low j g) (fresh i j l u) e

theorem all_phases {n t d h q B : Nat} (abc : Diophantine.ABC q B)
    (pn : 0<n) (fresh : Fresh n t) (ret : run n t=n)
    (room : B*(6*t)^(q+1)*2^t < (2^h)^(q+1))
    (no : ∀ i<t, ¬ Drop (run n i) t d) : Many n (h+d) t := by
  refine ⟨fun i => i,fun i j l u e => ?_⟩
  exact (collision abc pn fresh ret room l u e).elim (no i (by omega)) (no j u)

end Collatz.Factors
