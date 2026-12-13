import obstructions.overlap.Shared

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

theorem uniform_shared {x : Nat} (esc : Escapes x) (ox : x%2=1) (mx : x%3≠0)
    (N : Nat) :
    ∃ I, ∀ s ≥ I, ∀ d ≤ N, ∀ c ≤ N, c<d → ∀ r T y L, 2^(s+r)*run x (s+r)=2^T*y →
    d*s ≤ c*T+L → c*T ≤ d*s+L →
    (offset x s).gcd (offset (run x s) r) ≤
      2^L * (run x s ^ d * x^c + (cap+1)^d*(y^c*x^d)) := by
  let P := fun (d c s : Nat) => c<d → ∀ r T y L, 2^(s+r)*run x (s+r)=2^T*y →
    d*s ≤ c*T+L → c*T ≤ d*s+L →
    (offset x s).gcd (offset (run x s) r) ≤
      2^L * (run x s ^ d * x^c + (cap+1)^d*(y^c*x^d))
  have p (d c : Nat) : ∃ I, ∀ s ≥ I, P d c s := by
    by_cases h : c<d
    · obtain ⟨I,w⟩ := late_shared esc ox mx d c h
      exact ⟨I,fun s l _ r T y => w s l r T y⟩
    exact ⟨0,fun _ _ lt => False.elim (h lt)⟩
  obtain ⟨I,v⟩ := finite_index (fun d s => ∀ c ≤ N, P d c s)
    (fun d => finite_index (P d) (p d) N) N
  exact ⟨I,v⟩

theorem dichotomy (plane : Plane.Vojta) (q : Nat) (pq : 0<q)
    {x : Nat} (esc : Escapes x) (ox : x%2=1) (mx : x%3≠0) :
    ∃ B N I : Nat, ∀ s ≥ I, ∀ r > N, ∀ e y R k, 0<R →
    run x (s+r)=2^e*y → y%2=1 → run x s%2=1 →
    offset x s * offset (run x s) r ∣ R^k →
    (2^(s+r))^(q+1) ≤ B*(x*(6*x*R))^(q+1)*(3^(s+r)*(x+1)) ∨
    ∃ d c : Nat, c<d ∧ d≤N ∧
      (offset x s).gcd (offset (run x s) r) ≤
        2^N * (run x s ^ d * x^c + (cap+1)^d*(y^c*x^d)) := by
  obtain ⟨B,N,u⟩ := union_bound plane q pq
  obtain ⟨I,v⟩ := uniform_shared esc ox mx N
  refine ⟨B,N,I+1,fun s l r m e y R k pR endpt oy odd h => ?_⟩
  rcases u x (s+r) e y ox (by omega) endpt oy s r R k rfl (by omega) (by omega) pR odd h with z|z
  · exact Or.inl z
  obtain ⟨d,c,pd,f,g,a,b⟩ := slope z
  have lt : c<d := by
    apply Classical.byContradiction
    intro no
    have := Nat.mul_le_mul_right (s+r+e) (show d≤c by omega)
    rw [Nat.mul_add d,Nat.mul_add d] at this
    have := Nat.le_mul_of_pos_left r pd
    omega
  exact Or.inr ⟨d,c,lt,f,v s (by omega) d f c g lt r (s+r+e) y N
    (by rw [endpt,← Nat.mul_assoc,← Nat.pow_add]) a b⟩


/-- Bin the residues of i*s mod t into intervals of width t/D+1. -/
theorem approximate (s t D : Nat) (p : 0<D) (far : s+t/D<t) :
    ∃ d c : Nat, c<d ∧ d≤D+1 ∧ d*s≤c*t+t/D ∧ c*t≤d*s+t/D := by
  let w := t/D+1
  have pos : 0<t := Nat.lt_of_le_of_lt (Nat.zero_le _) far
  have pw : 0<w := Nat.succ_pos _
  obtain ⟨i,j,l,b,e⟩ := pigeon D (fun i => (i*s%t)/w) (fun i _ =>
    Nat.le_trans (Nat.div_le_div_right (Nat.le_of_lt (Nat.mod_lt _ pos)))
      (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul pw).mpr (Nat.lt_mul_div_succ t p))))
  have close : j*s%t ≤ i*s%t+t/D ∧ i*s%t ≤ j*s%t+t/D := by
    have a := (Nat.div_le_iff_le_mul pw).mp (Nat.le_of_eq e)
    have h := (Nat.div_le_iff_le_mul pw).mp (Nat.le_of_eq e.symm)
    have u := Nat.div_mul_le_self (i*s%t) w
    have v := Nat.div_mul_le_self (j*s%t) w
    unfold w at *
    omega
  let d := j-i
  let c := j*s/t-i*s/t
  have m := Nat.mul_le_mul_right s (Nat.le_of_lt l)
  have n := Nat.div_le_div_right (c:=t) m
  have a : d*s≤c*t+t/D ∧ c*t≤d*s+t/D := by
    unfold d c
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm (j*s/t),Nat.mul_comm (i*s/t)]
    have := Nat.div_add_mod (i*s) t
    have := Nat.div_add_mod (j*s) t
    omega
  refine ⟨d,c,?_,by unfold d; omega,a⟩
  apply Classical.byContradiction
  intro no
  have z := Nat.mul_le_mul_left d far
  rw [Nat.mul_succ,Nat.mul_add] at z
  have := Nat.mul_le_mul_right t (show d≤c by omega)
  have := Nat.le_mul_of_pos_left (t/D) (show 0<d by unfold d; omega)
  have : 0<d := by unfold d; omega
  omega

private theorem short_bound {x s : Nat} (o : x%2=1) (p : 0<s) :
    0<offset x s ∧ offset x s ≤ 3^s*(x+1) := by
  constructor
  · have := Grouping.unit x s
    cases s with
    | zero => omega
    | succ k => rw [odds,o] at this; omega
  have := Sparse.growth x s
  rw [Nat.mul_add,identity] at this
  omega

/-- Uniform in every split with two nonzero offsets, including those with even middle
value. H can be any common upper bound as specified below. -/
theorem all_cuts {x : Nat} (esc : Escapes x) (ox : x%2=1) (mx : x%3≠0)
    (D : Nat) (p : 0<D) :
    ∃ I, ∀ s r H : Nat, 0<s → 0<r → 0<odds (run x s) r →
    cap+1 ≤ H → x+1 ≤ H → run x s+1 ≤ H → run x (s+r) ≤ H →
    (offset x s).gcd (offset (run x s) r) ≤
      3^(I+(s+r)/D) * (2*(H^(D+1))^3) := by
  obtain ⟨I,v⟩ := uniform_shared esc ox mx (D+1)
  refine ⟨I,fun s r H ps pr odd ch xh uh yh => ?_⟩
  have ph : 0<H := Nat.lt_of_le_of_lt (Nat.zero_le x) xh
  have hh : H ≤ 2*(H^(D+1))^3 := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0<2))
    rw [← Nat.pow_mul]
    simpa using Nat.pow_le_pow_right ph (show 1≤(D+1)*3 by omega)
  by_cases a : s<I
  · have z := short_bound ox ps
    exact Nat.le_trans (Nat.le_of_dvd z.1 (Nat.gcd_dvd_left ..))
      (Nat.le_trans z.2 (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
        (Nat.le_trans (Nat.le_of_lt a) (Nat.le_add_right ..))) (Nat.le_trans xh hh)))
  by_cases b : r ≤ (s+r)/D
  · have z : 0<offset (run x s) r := by have := Grouping.unit (run x s) r; omega
    have m := Sparse.growth (run x s) r
    rw [Nat.mul_add,identity] at m
    exact Nat.le_trans (Nat.le_of_dvd z (Nat.gcd_dvd_right ..))
      (Nat.le_trans (show offset (run x s) r ≤ 3^r*(run x s+1) by omega)
        (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
          (Nat.le_trans b (Nat.le_add_left ..))) (Nat.le_trans uh hh)))
  obtain ⟨d,c,l,w,f,g⟩ := approximate s (s+r) D p (Nat.add_lt_add_left (Nat.lt_of_not_ge b) s)
  have cw := Nat.le_trans (Nat.le_of_lt l) w
  have z := v s (Nat.le_of_not_gt a) d w c cw l r (s+r) (run x (s+r)) _ rfl f g
  apply Nat.le_trans z
  apply Nat.mul_le_mul (Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤3) _)
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))
  have pow {u k : Nat} (m : u≤H) (n : k≤D+1) : u^k ≤ H^(D+1) :=
    Nat.le_trans (Nat.pow_le_pow_left m _) (Nat.pow_le_pow_right ph n)
  rw [Nat.two_mul]
  have x0 := Nat.le_of_lt xh
  apply Nat.add_le_add
  · rw [Nat.pow_succ _ 2,Nat.pow_two]
    exact Nat.le_trans (Nat.mul_le_mul (pow (Nat.le_of_lt uh) w) (pow x0 cw))
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos ph))
  rw [Nat.pow_succ _ 2,Nat.mul_comm (_^2),Nat.pow_two]
  exact Nat.mul_le_mul (pow ch w) (Nat.mul_le_mul (pow yh cw) (pow x0 w))

end Collatz.Joint
