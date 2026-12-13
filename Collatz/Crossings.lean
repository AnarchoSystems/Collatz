import Collatz.Tracking
import Collatz.Frequency

namespace Collatz.Range.Level

variable {b x t k h : Nat}

noncomputable def changes (b x : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => changes b x t + changeBit b (run x t)

noncomputable def climbs (b x : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => climbs b x t + changeBit b (run x t)*(run x t%2)

theorem changes_add (b x i j : Nat) :
    changes b x (i+j)=changes b x i+changes b (run x i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc,changes,changes,ih,run_add,Nat.add_assoc]

theorem balance (p : 0<b) (floor : ∀ i≤t, b≤run x i) :
    changes b x t+lvl b (run x t)=lvl b x+2*climbs b x t ∧
    lvl b (run x t)≤lvl b x+climbs b x t := by
  induction t with
  | zero => simp [run,changes,climbs]
  | succ t ih =>
    have := ih (fun i l => floor i (by omega))
    have v := floor (t+1) (Nat.le_refl _)
    rw [run_add] at v
    have d := shift p (floor t (by omega)) v
    rw [changes,climbs,run_add]
    change changes b x t+changeBit b (run x t)+lvl b (step (run x t))=_ ∧
      lvl b (step (run x t))≤_
    rcases d with d|⟨a,⟨u,_⟩|⟨u,_⟩⟩
    · rw [d.1,Nat.zero_mul]; omega
    · rw [a,u]; omega
    rw [a,u]; omega

theorem climbs_mono {i : Nat} (l : i≤t) : climbs b x i≤climbs b x t := by
  induction t with
  | zero => rw [Nat.eq_zero_of_le_zero l] <;> exact Nat.le_refl _
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le l with rfl|u
    · exact Nat.le_refl _
    rw [climbs]
    exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

theorem no_change (z : changes b x t=0) {i : Nat} (l : i≤t) :
    lvl b (run x i)=lvl b x := by
  induction t generalizing i with
  | zero => rw [Nat.eq_zero_of_le_zero l]; rfl
  | succ t ih =>
    rw [changes] at z
    have u : changes b x t=0 := by omega
    rcases Nat.eq_or_lt_of_le l with rfl|v
    · have h := ih u (i:=t) (Nat.le_refl _)
      unfold changeBit at z
      split at z
      · rename_i e; rw [run_add]; exact e.symm.trans h
      omega
    exact ih u (by omega)

theorem must_change (p : 0<b) (floor : ∀ i≤2*k+1, b≤run x i)
    (fresh : Fresh x (k+2)) (size : 2*x<2^k) : 0<changes b x (2*k+1) := by
  apply Nat.pos_of_ne_zero
  intro z
  have v := (at_level p (floor 0 (Nat.zero_le _))).1
  apply short_stay (m:=b*3^lvl b x) (by change b*3^lvl b x≤x at v; omega) fresh
  intro i l
  have a := (at_level p (floor i l)).box
  rw [no_change z l] at a
  omega


theorem pace (p : 0<b) (floor : ∀ i≤t, b≤run x i) (fresh : Fresh x t)
    (pk : 0<k) (size : ∀ i≤t, 2*run x i<2^k) :
    t < (2*k+1)*(changes b x t+1) := by
  let B := 2*k+1
  have count (s : Nat) (l : B*s≤t) : s≤changes b x (B*s) := by
    induction s with
    | zero => exact Nat.zero_le _
    | succ s ih =>
      rw [Nat.mul_succ] at l ⊢
      have fr : Fresh (run x (B*s)) (k+2) := by
        intro i j a u
        rw [← run_add,← run_add]
        exact fresh _ _ (by omega) (by have hb : B=2*k+1 := rfl; omega)
      have v : 0<changes b (run x (B*s)) B :=
        must_change p (fun i a => by rw [← run_add]; exact floor _ (by have hb : B=2*k+1 := rfl; omega))
          fr (size _ (by omega))
      have := ih (by omega)
      rw [changes_add]
      omega
  apply Nat.lt_of_not_ge
  intro l
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le l
  have u := count _ l
  have w : changes b x t=changes b x ((2*k+1)*(changes b x t+1))+
      changes b (run x ((2*k+1)*(changes b x t+1))) r :=
    (congrArg (changes b x) e).trans (changes_add ..)
  unfold B at u
  omega

theorem travel (p : 0<x) (floor : ∀ i≤t, x≤run x i) (fresh : Fresh x t)
    (size : x<2^h) :
    t < (2*(h+2*climbs x x t+3)+1)*(2*climbs x x t+1) := by
  have zero : lvl x x=0 := (at_level p (Nat.le_refl x)).unique
    ⟨by simp,by simp; omega⟩
  have d := (balance p floor).1
  rw [zero] at d
  apply Nat.lt_of_lt_of_le (pace p floor fresh (k:=h+2*climbs x x t+3) (by omega) ?_)
    (Nat.mul_le_mul_left _ (by omega))
  intro i l
  have a := (balance p (t:=i) (fun j u => floor j (by omega))).2
  rw [zero] at a
  have := climbs_mono (b:=x) (x:=x) l
  have v := Nat.pow_le_pow_right (by decide : 0<3)
    (show lvl x (run x i)+1 ≤ climbs x x t+1 by omega)
  have w := Nat.le_trans v (Nat.pow_le_pow_left (by decide : 3≤2^2) _)
  have z := Nat.lt_of_lt_of_le (at_level p (floor i l)).2
    (Nat.mul_le_mul (Nat.le_of_lt size) w)
  rw [← Nat.pow_mul,← Nat.pow_add] at z
  rw [show h+2*climbs x x t+3=h+2*(climbs x x t+1)+1 by omega,Nat.pow_succ']
  omega


private theorem absorb {u : Nat} (a : 10≤u) : 64*(u+1)≤2^u := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le a
  clear a
  induction i with
  | zero => decide
  | succ i ih =>
    rw [← Nat.add_assoc,Nat.pow_succ]
    omega

private theorem scale (big : 2000000<t) (l : x≤t^16) :
    ∃ h N, x<2^h ∧ 2*h+7≤2*N ∧ N*N≤t := by
  let k := t.log2 / 2
  have d := Nat.log2_self_le (Nat.ne_of_gt (by omega : 0<t))
  have e : t<2^(t.log2+1) := Nat.lt_log2_self
  have a : 10≤k := by
    apply Nat.le_of_not_gt
    intro b
    have := Nat.pow_le_pow_right (by decide : 0<2)
      (by unfold k at b; omega : t.log2+1≤20)
    omega
  have w := absorb a
  refine ⟨32*(k+1),2^k,?_,by omega,?_⟩
  · have g := Nat.lt_of_le_of_lt l (Nat.pow_lt_pow_left e (by decide : 16≠0))
    rw [← Nat.pow_mul] at g
    exact Nat.lt_of_lt_of_le g (Nat.pow_le_pow_right (by decide) (by unfold k; omega))
  rw [← Nat.pow_add]
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold k; omega)) d

private theorem quadratic {u N : Nat} (v : t<(2*N+4*u)*(2*u+1))
    (l : N*N≤t) : t<36*(u+1)^2 := by
  apply Nat.lt_of_not_ge
  intro b
  have z : 6*(u+1)*N≤t := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
    rw [Nat.mul_pow,Nat.mul_pow,show 6^2=36 by decide,Nat.pow_two N,Nat.pow_two t]
    exact Nat.mul_le_mul b l
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add (4*u),Nat.mul_one,Nat.mul_one,
    Nat.mul_assoc 2 N,Nat.mul_assoc 4 u,Nat.mul_left_comm N 2,Nat.mul_left_comm u 2] at v
  rw [Nat.pow_two,Nat.add_mul,Nat.one_mul,Nat.mul_add u,Nat.mul_one] at b
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul,Nat.mul_comm u N] at z
  omega

theorem long_travel (large : 65536≤x) (floor : ∀ i, x≤run x i)
    (ret : run x t=x) (fresh : Fresh x t) (big : 2000000<t) (ext : LogBound) :
    t<36*(climbs x x t+1)^2 := by
  obtain ⟨d,N,a,v,w⟩ := scale big (tall_min large floor ret big ext)
  apply quadratic (N:=N) _ w
  exact Nat.lt_of_lt_of_le (travel (by omega) (fun i _ => floor i) fresh a)
    (Nat.mul_le_mul_right _ (by omega))

theorem cycle_travel (big : 2<x) (floor : ∀ i, x≤run x i)
    (pt : 0<t) (ret : run x t=x) (fresh : Fresh x t) (ext : LogBound) :
    t<100*(climbs x x t+1)^2 := by
  have large : 65536≤x := by
    apply Nat.le_of_not_gt
    intro l
    obtain ⟨j,e⟩ := hits x (descentOK_sound _ _ small_65536 x (by omega) l)
    exact Nat.not_le_of_lt big (cycle_trivial _ _ _ pt ret e)
  by_cases s : t≤2000000
  · have a := finite_min large floor pt ret s
    have v := travel (by omega) (fun i _ => floor i) fresh (h:=66) (by omega)
    have d : 485≤t := Nat.le_of_not_gt (fun b =>
      Nat.not_le_of_lt big (no_short_cycles _ _ (by omega) pt b ret))
    generalize climbs x x t = u at *
    have j : 2≤u := by
      by_cases z : u=0
      · rw [z] at v; omega
      by_cases z' : u=1
      · rw [z'] at v; omega
      omega
    have := Nat.mul_le_mul_left u j
    rw [Nat.pow_two,Nat.add_mul,Nat.one_mul,Nat.mul_add u,Nat.mul_one]
    rw [show 2*(66+2*u+3)+1=139+4*u by omega,Nat.add_mul,Nat.mul_add (4*u),Nat.mul_one,Nat.mul_assoc 4 u,Nat.mul_left_comm u 2] at v
    omega
  have := long_travel large floor ret fresh (by omega) ext
  omega

end Collatz.Range.Level
