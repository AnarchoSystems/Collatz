import Collatz.Shared

namespace Collatz.Joint
open Grouping

private theorem peak (f : Nat → Nat) (L : Nat) (h : ∀ i, f i ≤ L) :
    ∃ i, ∀ j, f j ≤ f i := by
  induction L with
  | zero => exact ⟨0,fun j => Nat.le_trans (h j) (Nat.zero_le _)⟩
  | succ l ih =>
    by_cases g : ∃ i, f i=l+1
    · obtain ⟨i,e⟩ := g
      exact ⟨i,fun j => e ▸ h j⟩
    exact ih fun i => by have := h i; have a : f i ≠ l+1 := fun e => g ⟨i,e⟩; omega

private theorem separate (A B : Nat → Nat) (K H c : Nat)
    (pos : ∀ i, 0<B i) (mon : ∀ i j, i ≤ j → A i * B j ≤ A j * B i)
    (lo : ∀ i, 0<i → K * B i + B i ≤ K * A i)
    (hi : ∀ i, A i ≤ H * B i) :
    ∃ I, ∀ s ≥ I, ∀ t, A t^c * B s^(c+1) < A s^(c+1) * B t^c := by
  obtain ⟨i,m⟩ := peak (fun j => K*A j^c/B j^c) (K*H^c) (fun j => by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm (B j^c),Nat.mul_assoc,← Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hi j) _))
  refine ⟨i+1,fun s l t => ?_⟩
  let n := K*A i^c/B i^c
  have g : n * B s^c ≤ K * A s^c := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (pos i) : 0<B i^c)
    rw [Nat.mul_right_comm]
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..))
    rw [Nat.mul_assoc,Nat.mul_assoc,← Nat.mul_pow,← Nat.mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mon i s (by omega)) _)
  have f := lo s (by omega)
  have z : B s ≤ A s := by
    apply Classical.byContradiction
    intro no
    have := Nat.mul_le_mul_left K (by omega : A s ≤ B s)
    have := pos s
    omega
  have step : (n+1)*B s^(c+1) ≤ K*A s^(c+1) := by
    rw [Nat.succ_mul,Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc]
    apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ g)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left z c)))
    rw [Nat.mul_right_comm K, Nat.mul_comm (A s^c),← Nat.add_mul,Nat.mul_right_comm K]
    exact Nat.mul_le_mul_right _ f
  have p := (Nat.div_lt_iff_lt_mul (Nat.pow_pos (pos t))).mp
    (show K*A t^c/B t^c < n+1 from Nat.lt_succ_of_le (m t))
  apply Nat.lt_of_mul_lt_mul_left (a:=K)
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  have h := Nat.mul_lt_mul_of_pos_right p (Nat.pow_pos (pos s) : 0<B s^(c+1))
  rw [Nat.mul_right_comm (n+1)] at h
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right _ step)

private theorem monotone (x i j : Nat) (l : i≤j) :
    2^i*run x i * (3^odds x j*x) ≤ 2^j*run x j * (3^odds x i*x) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [odds_add,Nat.pow_add,run_add,Nat.pow_add,Nat.mul_assoc (2^i) (2^k),identity (run x i),
    Nat.mul_add (2^i),Nat.add_mul]
  apply Nat.le_trans _ (Nat.le_add_right ..)
  exact Nat.le_of_eq (by ac_rfl)

/-- Every fixed interior rational slope admits a uniform late-cut bound
on a nonrepeating trajectory. No Diophantine conjecture is used here. -/
theorem late_shared {x : Nat} (esc : Escapes x) (ox : x%2=1) (mx : x%3≠0)
    (d c : Nat) (lt : c<d) :
    ∃ I, ∀ s ≥ I, ∀ r T y N, 2^(s+r)*run x (s+r)=2^T*y →
    d*s ≤ c*T+N → c*T ≤ d*s+N →
    (offset x s).gcd (offset (run x s) r) ≤
      2^N * (run x s ^ d * x^c + (cap+1)^d*(y^c*x^d)) := by
  let A := fun i => 2^i*run x i
  let B := fun i => 3^odds x i*x
  have pos (i : Nat) : 0<B i := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have low (i : Nat) : B i ≤ A i := by
    unfold A B; rw [identity]; omega
  have hi (i : Nat) : A i ≤ (cap+1)*B i := by
    have h := uniform x i esc.high mx esc.sep (fun a b e _ => esc a b e)
    rw [Nat.mul_comm x,Nat.mul_comm _ cap] at h
    apply (Nat.pow_le_pow_iff_left (by decide : 9≠0)).mp
    rw [Nat.mul_pow (cap+1)]
    apply Nat.le_trans h
    apply Nat.mul_le_mul_right
    exact Nat.le_trans (Nat.le_succ _) (by
      simpa using Nat.pow_le_pow_right (show 0<cap+1 by omega) (by decide : 1≤9))
  have start (i : Nat) (p : 0<i) : B 1*B i+B i ≤ B 1*A i := by
    have e : A 1=B 1+1 := by
      unfold A B
      rw [identity,offset,offset,ox]; simp [odds,ox]
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,← e,Nat.mul_comm (B 1)]
    exact monotone x 1 i p
  obtain ⟨I,h⟩ := separate A B (B 1) (cap+1) c pos (monotone x) start hi
  refine ⟨I+1,fun s l r T y N e a b => shared ox (by omega) e a b ?_ ?_⟩
  · rw [← e]
    obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le lt
    rw [eq,Nat.pow_add (3^odds x s*x),Nat.pow_add (2^s*run x s),← Nat.mul_assoc,Nat.mul_right_comm _ _ ((3^odds x (s+r)*x) ^ c)]
    exact Nat.mul_lt_mul_of_lt_of_le (h s (by omega) (s+r))
      (Nat.pow_le_pow_left (low s) k) (Nat.pow_pos (Nat.lt_of_lt_of_le (pos s) (low s)))
  rw [← e]
  have z := Nat.mul_le_mul (Nat.pow_le_pow_left (hi s) d) (Nat.pow_le_pow_left (low (s+r)) c)
  rw [Nat.mul_pow (cap+1), Nat.mul_assoc ((cap+1)^d),Nat.mul_comm (B s^d)] at z
  exact z


private theorem finite_index (P : Nat → Nat → Prop) (h : ∀ i, ∃ I, ∀ s ≥ I, P i s)
    (n : Nat) : ∃ I, ∀ s ≥ I, ∀ i ≤ n, P i s := by
  induction n with
  | zero =>
    obtain ⟨I,m⟩ := h 0
    exact ⟨I,fun s l i e => by rw [show i=0 by omega]; exact m s l⟩
  | succ n ih =>
    obtain ⟨I,a⟩ := ih
    obtain ⟨J,b⟩ := h (n+1)
    refine ⟨I+J,fun s l i e => ?_⟩
    by_cases v : i=n+1
    · rw [v]; exact b s (by omega)
    exact a s (by omega) i (by omega)

theorem dichotomy (plane : Plane.Vojta) (q : Nat) (pq : 0<q)
    {x : Nat} (esc : Escapes x) (ox : x%2=1) (mx : x%3≠0) :
    ∃ B N I : Nat, ∀ s ≥ I, ∀ r > N, ∀ e y R k,
    run x (s+r)=2^e*y → y%2=1 → run x s%2=1 →
    offset x s * offset (run x s) r ∣ R^k →
    (2^(s+r))^(q+1) ≤ B*(x*(6*x*R))^(q+1)*(3^(s+r)*(x+1)) ∨
    ∃ d c : Nat, c<d ∧ d≤N ∧
      (offset x s).gcd (offset (run x s) r) ≤
        2^N * (run x s ^ d * x^c + (cap+1)^d*(y^c*x^d)) := by
  obtain ⟨B,N,u⟩ := union_bound plane q pq
  let P := fun (d c s : Nat) => c<d → ∀ r T y, 2^(s+r)*run x (s+r)=2^T*y →
    d*s ≤ c*T+N → c*T ≤ d*s+N →
    (offset x s).gcd (offset (run x s) r) ≤
      2^N * (run x s ^ d * x^c + (cap+1)^d*(y^c*x^d))
  have p (d c : Nat) : ∃ I, ∀ s ≥ I, P d c s := by
    by_cases h : c<d
    · obtain ⟨I,w⟩ := late_shared esc ox mx d c h
      exact ⟨I,fun s l _ r T y => w s l r T y N⟩
    exact ⟨0,fun _ _ lt => False.elim (h lt)⟩
  obtain ⟨I,v⟩ := finite_index (fun d s => ∀ c ≤ N, P d c s)
    (fun d => finite_index (P d) (p d) N) N
  refine ⟨B,N,I+1,fun s l r m e y R k endpt oy odd h => ?_⟩
  rcases u x (s+r) e y ox (by omega) endpt oy s r R k rfl (by omega) (by omega) odd h with z|z
  · exact Or.inl z
  obtain ⟨d,c,pd,f,g,a,b⟩ := slope z
  have lt : c<d := by
    apply Classical.byContradiction
    intro no
    have := Nat.mul_le_mul_right (s+r+e) (show d≤c by omega)
    rw [Nat.mul_add d,Nat.mul_add d] at this
    have := Nat.le_mul_of_pos_left r pd
    omega
  exact Or.inr ⟨d,c,lt,f,v s (by omega) d f c g lt r (s+r+e) y
    (by rw [endpt,← Nat.mul_assoc,← Nat.pow_add]) a b⟩

end Collatz.Joint
