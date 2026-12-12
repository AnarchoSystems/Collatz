import obstructions.transport.Energy

namespace Collatz.Energy
open TopBit Boundaries

theorem pair (x t : Nat) :
    cost (t+1) x + cost (t+1) (x+2^t) = 2*cost t x + 2 := by
  unfold cost
  rw [Horizon.flip,odds_add,odds,odds,Nat.add_zero]
  have aux (a b : Nat) : sq a b + 2*a*b = a^2+b^2 := by
    unfold sq
    rcases Nat.le_total a b with h|h
    · have : a+(b-a)=b := by omega
      rw [Nat.sub_eq_zero_of_le h]
      grind
    · have : b+(a-b)=a := by omega
      rw [Nat.sub_eq_zero_of_le h]
      grind
  have a := aux (2*odds x t) t
  have b := aux (2*odds x t) (t+1)
  have c := aux (2*(odds x t+1)) (t+1)
  rcases (show run x t%2=0 ∨ run x t%2=1 by omega) with e|e <;> rw [e] <;> grind

theorem exact_block (t a : Nat) : total (cost t) a (2^t) = 2^t*t := by
  induction t with
  | zero => simp [total,cost,sq,odds]
  | succ t ih =>
    have w (m : Nat) : total (cost (t+1)) a m + total (cost (t+1)) (a+2^t) m =
        2*total (cost t) a m + 2*m := by
      induction m with
      | zero => simp [total]
      | succ m hm =>
        have u := pair (a+m) t
        rw [Nat.add_right_comm a] at u
        simp only [total]
        omega
    rw [Nat.pow_succ,Nat.mul_two,split_total,w,ih,Nat.mul_succ,Nat.add_mul]
    omega

theorem fresh (k t a : Nat) (l : t≤k) : total (cost t) a (2^k) = 2^k*t := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  clear l
  induction r generalizing a with
  | zero => exact exact_block t a
  | succ r ih =>
    rw [← Nat.add_assoc,Nat.pow_succ,Nat.mul_two,split_total,ih,ih,Nat.add_mul]

theorem late_exact (k t s : Nat) (l : s+t≤k) :
    total (fun x => cost s (run x t)) 1 (2^k) = 2^k*s := by
  have p : Period (cost s) (2^s) := by
    intro x
    have := Horizon.shift_odds x s 1
    simp only [Nat.mul_one] at this
    unfold cost
    rw [this]
  have h := iter _ _ t p
  rw [exact_block,← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm t s] at h
  let f (x : Nat) := cost s (run x t)
  have q (d : Nat) (hd : s+t≤d) (x : Nat) : f (x+2^d)=f x := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hd
    unfold f
    rw [show s+t+j = t+(s+j) by omega,Nat.pow_add,affine,Nat.pow_add 2 s,
      Nat.mul_left_comm (3^_)]
    unfold cost
    rw [Horizon.shift_odds]
  have z (d : Nat) (hd : s+t≤d) : total f 0 (2^d) = 2^d*s := by
    induction hd with
    | refl => exact h
    | @step d h' ih => rw [Nat.pow_succ,twice _ _ (q d h'),ih]; ac_rfl
  have a := split_total f 0 1 (2^k)
  rw [Nat.add_comm 1,total,total,q k l 0,Nat.zero_add,Nat.zero_add] at a
  change total f 1 (2^k) = _
  have := z k l
  rw [total] at a
  omega


theorem fresh_both (k t : Nat) (l : t+t≤k) :
    late k t = energy k t ∧ contrast k t = 2*energy k t := by
  have a : late k t = energy k t := (late_exact k t t l).trans (fresh k t 1 (by omega)).symm
  have h := identity k t
  rw [a,energy,energy,fresh k _ _ l,fresh k t 1 (by omega),Nat.mul_add] at h
  refine ⟨a,?_⟩
  rw [energy,fresh k t 1 (by omega)]
  omega

theorem tail_cost (x s d : Nat) : cost (s+d) x ≤ 2*cost s x + 2*d^2 := by
  have aux (a b : Nat) : sq a b = ((a-b)+(b-a))^2 := by
    unfold sq
    rcases Nat.le_total a b with h|h
    · simp [Nat.sub_eq_zero_of_le h]
    · simp [Nat.sub_eq_zero_of_le h]
  have bound (u v : Nat) : (u+v)^2 ≤ 2*u^2+2*v^2 := by
    rcases Nat.le_total u v with h|h
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
      grind
    · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
      grind
  unfold cost
  rw [aux,aux,odds_add]
  have := odds_le (run x s) d
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (bound _ _)

theorem beyond (k t : Nat) (l : t≤k) (p : (t+t-k)^2 ≤ t) :
    late k t ≤ energy k t + 3*2^k*t ∧ energy k t ≤ contrast k t + 2^k*t := by
  let d := t+t-k
  let s := t-d
  have e : t=s+d := by unfold s d; omega
  have h := sum_mono 1 (2^k) (fun x => tail_cost (run x t) s d)
  rw [← e,sum_plus,sum_scale,sum_constant,late_exact k t s (by omega)] at h
  rw [energy,fresh k t 1 l]
  have u := Nat.mul_le_mul_left (2^k) (show d^2 ≤ t from p)
  have w := Nat.mul_le_mul_left (2^k) (show s ≤ t by omega)
  rw [Nat.mul_left_comm (2^k) 2] at h
  rw [Nat.mul_assoc 3]
  unfold late
  omega


/-- The remaining estimates need only be supplied after the overlap region. -/
def Outside := ∃ C : Nat, ∀ L, ∃ k ≥ L, ∀ j < k, let t := 2^j
  t < (t+t-k)^2 →
    late k t ≤ energy k t + C*2^k*t ∧ energy k t ≤ contrast k t + C*2^k*t

theorem of_outside (h : Outside) : Conjecture := by
  apply of_control
  obtain ⟨C,f⟩ := h
  refine ⟨C+3,fun L => ?_⟩
  obtain ⟨k,l,w⟩ := f L
  have g (j : Nat) (p : j<k) :
      late k (2^j) ≤ energy k (2^j) + (C+3)*2^k*2^j ∧
      energy k (2^j) ≤ contrast k (2^j) + (C+3)*2^k*2^j := by
    let t := 2^j
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 3,Nat.mul_comm 3 (2^k * 2^j)]
    by_cases q : t < (t+t-k)^2
    · obtain ⟨a,b⟩ := w j p q
      omega
    have r : t≤k := by
      have u := Nat.le_self_pow (by decide : 2≠0) (t+t-k)
      omega
    obtain ⟨a,b⟩ := beyond k t r (by omega)
    rw [Nat.mul_assoc 3] at a
    unfold t at *
    omega
  exact ⟨k,l,fun j p => (g j p).1,fun j p => (g j p).2⟩

end Collatz.Energy
