import Sieve.Binom

/-! A finite fraction-of-completions version of F2. -/
namespace Collatz.SieveProof

private theorem pin {n k d j : ℕ} (hj : j ≤ d) (ho : n + 16*d ≤ 16*k)
    (hz : n + 16*d + 16*k ≤ 16*n) :
    n.choose k ≤ 16^d * (n-d).choose (k-j) := by
  induction d generalizing n k j with
  | zero => simp [show j=0 by omega]
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases j with
      | zero =>
        have step : (n+1).choose k ≤ 16*n.choose k := by
          apply Nat.le_of_mul_le_mul_right _ (show 0<n+1-k by omega)
          rw [← Nat.choose_mul_succ_eq, Nat.mul_assoc, Nat.mul_left_comm 16]
          exact Nat.mul_le_mul_left _ (by omega)
        rw [Nat.pow_succ',Nat.mul_assoc,Nat.succ_sub_succ_eq_sub]
        exact step.trans (Nat.mul_le_mul_left _ (ih (n:=n) (k:=k) (Nat.zero_le d) (by omega) (by omega)))
      | succ j =>
        cases k with
        | zero => omega
        | succ k =>
          have step : (n+1).choose (k+1) ≤ 16*n.choose k := by
            apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
            rw [← Nat.add_one_mul_choose_eq, Nat.mul_assoc,Nat.mul_left_comm 16,
              Nat.mul_comm (n+1)]
            exact Nat.mul_le_mul_left _ (by omega)
          rw [Nat.pow_succ',Nat.mul_assoc,Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]
          exact step.trans (Nat.mul_le_mul_left _ (ih (n:=n) (k:=k) (show j≤d by omega) (by omega) (by omega)))

/-- For every R and arbitrarily large t, the same b works for every
prefix. The loss is at most 5gt times 2^(t/R), against the *actual*
number of fixed-weight completions of that prefix. -/
theorem fraction (M L r : ℕ) (pm : 0 < M) (cr : r.Coprime M) :
    ∃ g, 0 < g ∧ g.Coprime 6 ∧ ∀ R T : ℕ, ∃ t a b loss : ℕ,
      T ≤ t ∧ loss*R ≤ t ∧ L < b ∧ b%M = r%M ∧ b%2 = 1 ∧ b%3 ≠ 0 ∧
      Combined.Scale L g t a b ∧ ∀ p : List Bool, p.length = t/8 →
        ∃ X : List ℕ, X.Nodup ∧ 0 < X.length ∧
          (t-t/8).choose (a-Family.count p) ≤ 2^loss * (5*g*t*X.length) ∧
          ∀ x ∈ X, ∃ tail : List Bool, x.Coprime b ∧ Family.trace b x (p++tail) x ∧
            (p++tail).length = t ∧ Family.count (p++tail) = a ∧
            ∀ k, L*b < Family.runB b x k := by
  obtain ⟨g,pg,cg,f⟩ := entropy_all M L r pm cr
  refine ⟨g,pg,cg,fun R T => ?_⟩
  let c := 12*R + 48
  obtain ⟨t,a,b,ht,l,m,o,u,s,v⟩ := f c (by unfold c; omega) (T+(c+2)*(c+2))
  let N := (t-t/8)/(c+2)
  let pad := (t-t/8)%(c+2)
  let d := 2*N+pad
  have e : (c+2)*N + pad = t-t/8 := Nat.div_add_mod ..
  have hp : pad < c+2 := Nat.mod_lt _ (by omega)
  have dn : (c+2)*d ≤ 3*t := by
    have := Nat.mul_le_mul_left (c+2) (Nat.le_of_lt hp)
    unfold d
    rw [Nat.mul_add, Nat.mul_left_comm (c+2) 2]
    omega
  have small : 16*d ≤ t := by
    have := Nat.mul_le_mul_right d (show 48≤c+2 by unfold c; omega)
    omega
  have loss : 4*d*R ≤ t := by
    have h := Nat.mul_le_mul_right d (show 12*R≤c+2 by unfold c; omega)
    rw [Nat.mul_assoc,Nat.mul_comm R] at h
    rw [Nat.mul_assoc]
    omega
  refine ⟨t,a,b,4*d,by omega,loss,l,m,o,u,s,fun p pl => ?_⟩
  obtain ⟨X,nd,pos,bd,gd⟩ := v p pl
  refine ⟨X,nd,pos,?_,gd⟩
  have cp := Combined.count_le p
  have lo := s.low
  have hi := s.high
  have w := pin (n:=t-t/8) (k:=a-Family.count p) (j:=N) (d:=d)
    (by unfold d; omega) (by omega) (by omega)
  have num : t-t/8-d=N*c := by
    rw [Nat.add_mul,Nat.mul_comm c] at e
    unfold d; omega
  rw [num] at w
  rw [Nat.pow_mul,show (2:ℕ)^4=16 by decide]
  apply w.trans
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos N)) bd

end Collatz.SieveProof
