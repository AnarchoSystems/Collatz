import Collatz.Growth

namespace Collatz.Moving

/-- All prime factors of n belong to the support of R. -/
def Supported (n R : Nat) := ∃ k, n ∣ R^k

/-- Integer input from moving binary forms over Q at eta=1/2.
The r affine factors are supplemented by the point at infinity. -/
def MovingBound (r K : Nat) :=
  ∀ (z H R : Nat) (A B : Fin r → Nat), 0<z → 2≤H → 0<R →
    (∀ i, 0<A i ∧ A i≤H ∧ B i≤H) →
    (∀ i j, i.val<j.val → B i*A j < B j*A i) →
    (∀ i, Supported (A i*z+B i) R) →
    z^(2*r-3) ≤ H^K*R^2

/-- c=0 observes x, c=1 observes 2x+1. -/
def value (c x i : Nat) := (c+1)*run x i+c
def slope (x i : Nat) := 3^odds x i
def kick (c x i : Nat) := if run x i%2=0 then c else 1
def offset (c x : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => 3^(run x i%2)*offset c x i + 2^i*kick c x i

variable {x c i j N r K R d : Nat}

theorem slope_succ (x i : Nat) :
    slope x (i+1)=3^(run x i%2)*slope x i := by
  unfold slope; rw [odds_add]; simp only [odds,Nat.add_zero,Nat.pow_add]
  rw [Nat.mul_comm]

theorem affine (c x i : Nat) :
    2^i*value c x i=slope x i*value c x 0+offset c x i := by
  induction i with
  | zero => simp [slope,odds,offset]
  | succ i ih =>
    have step_eq : 2*value c x (i+1) = 3^(run x i%2)*value c x i+kick c x i := by
      unfold value kick
      rw [run_add]
      simp only [run]
      unfold step
      split
      · rename_i h
        rw [h,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.mul_left_comm 2 (c+1),
          show 2*(run x i/2)=run x i by omega]; omega
      rename_i h
      rw [show run x i%2=1 by omega,Nat.pow_one]
      have a : 2*((3*run x i+1)/2)=3*run x i+1 := by omega
      rw [Nat.mul_add,Nat.mul_left_comm 2 (c+1),a,Nat.mul_add (c+1),
        Nat.mul_one,Nat.mul_left_comm (c+1) 3,Nat.mul_add 3]
      omega
    rw [Nat.pow_succ,Nat.mul_assoc,step_eq,Nat.mul_add,Nat.mul_left_comm (2^i),ih,
      Nat.mul_add,slope_succ,offset,Nat.mul_assoc (3^_),Nat.add_assoc]

theorem offset_size (hc : c≤1) (x i : Nat) : offset c x i+2^i ≤ 3^i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    rw [offset,Nat.pow_succ,Nat.pow_succ]
    have := Nat.mul_le_mul_right (offset c x i)
      (Nat.pow_le_pow_right (by decide : 0<3) (by omega : run x i%2≤1))
    have := Nat.mul_le_mul_left (2^i) (show kick c x i≤1 by unfold kick; split <;> omega)
    omega

theorem ordered (l : i<j) (pos : 0<kick c x i) :
    offset c x i*slope x j < offset c x j*slope x i := by
  induction j with
  | zero => omega
  | succ j ih =>
    have b : offset c x i*slope x j ≤ offset c x j*slope x i := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|u
      · exact Nat.le_refl _
      exact Nat.le_of_lt (ih u)
    rw [slope_succ,offset,Nat.mul_left_comm,Nat.add_mul,Nat.mul_assoc (3^_)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|u
    · exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) pos)
        (Nat.pow_pos (by decide)))
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (ih u) (Nat.pow_pos (by decide)))
      (Nat.le_add_right ..)


theorem value_pos (c : Nat) (p : 0<x) (i : Nat) : 0<value c x i :=
  Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos c) (run_pos x i p)) (Nat.le_add_right ..)

theorem value_bound (c x i : Nat) : value c x i ≤ 2^i*value c x 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    apply Nat.le_trans _ (Nat.mul_le_mul_left 2 ih)
    have h : run x (i+1)≤2*run x i := by
      rw [run_add,run,run]; unfold step; split <;> omega
    unfold value
    have := Nat.mul_le_mul_left (c+1) h
    rw [Nat.mul_left_comm (c+1) 2] at this
    omega

theorem Supported.extend {a b n : Nat} (h : Supported n a) (l : a ∣ b) :
    Supported n b := by
  obtain ⟨k,g⟩ := h
  obtain ⟨u,rfl⟩ := l
  exact ⟨k,Nat.dvd_trans g (by rw [Nat.mul_pow]; exact Nat.dvd_mul_right ..)⟩

theorem union_bound (ext : MovingBound r K) (px : 0<x) (hc : c≤1)
    (p : Fin r → Nat) (time : ∀ i, p i≤N)
    (inc : ∀ i j, i.val<j.val → p i<p j) (pos : ∀ i, 0<kick c x (p i))
    (pr : 0<R) (cover : ∀ i, Supported (value c x (p i)) R) :
    value c x 0^(2*r-3) ≤ (3^(N+1))^K*(2*R)^2 := by
  apply ext _ _ _ (fun i => slope x (p i)) (fun i => offset c x (p i))
    (value_pos c px 0) (by rw [Nat.pow_succ]; have := Nat.pow_pos (by decide : 0<3) (n:=N); omega)
    (by omega)
  · intro i
    have := time i
    have := odds_le x (p i)
    refine ⟨Nat.pow_pos (by decide),Nat.pow_le_pow_right (by decide) (by omega),?_⟩
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) (offset_size hc x (p i)))
      (Nat.pow_le_pow_right (by decide) (by omega))
  · exact fun i j l => ordered (inc i j l) (pos i)
  intro i
  rw [← affine]
  obtain ⟨k,h⟩ := cover i
  refine ⟨p i+k,?_⟩
  rw [Nat.mul_pow]
  exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega))
    (Nat.dvd_trans h (Nat.pow_dvd_pow _ (by omega)))

/-- A support budget for each individual value. -/
def Cheap (d z : Nat) := ∃ R, 0<R ∧ Supported z R ∧ R^d≤z^(d-1)

private theorem pool (r : Nat) (z : Fin r → Nat) (d Z : Nat)
    (low : ∀ i, Cheap d (z i)) (cap : ∀ i, z i≤Z) :
    ∃ R, 0<R ∧ (∀ i, Supported (z i) R) ∧ R^d≤Z^((d-1)*r) := by
  induction r with
  | zero => exact ⟨1,by decide,fun i => Fin.elim0 i,by simp⟩
  | succ r ih =>
    obtain ⟨R,p,g,b⟩ := ih (fun i => z i.succ) (fun i => low _) (fun i => cap _)
    obtain ⟨s,a,h,u⟩ := low 0
    refine ⟨R*s,Nat.mul_pos p a,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact h.extend (Nat.dvd_mul_left ..)
      | succ j => exact (g j).extend (Nat.dvd_mul_right ..)
    rw [Nat.mul_pow,Nat.mul_succ,Nat.pow_add]
    exact Nat.mul_le_mul b (Nat.le_trans u (Nat.pow_le_pow_left (cap _) _))


def budget (d K N : Nat) :=
  ((3^(N+1))^K*2^2)^d * (2^N)^(2*((d-1)*(2*d)))

theorem sparse (ext : MovingBound (2*d) K) (px : 0<x) (hc : c≤1) (pd : 0<d)
    (p : Fin (2*d) → Nat) (time : ∀ i, p i≤N)
    (inc : ∀ i j, i.val<j.val → p i<p j) (pos : ∀ i, 0<kick c x (p i))
    (low : ∀ i, Cheap d (value c x (p i))) : value c x 0^d ≤ budget d K N := by
  let z := value c x 0
  let w := (d-1)*(2*d)
  obtain ⟨R,pr,g,u⟩ := pool _ _ _ (2^N*z) low (fun i =>
    Nat.le_trans (value_bound c x (p i))
      (Nat.mul_le_mul_right z (Nat.pow_le_pow_right (by decide) (time i))))
  have h := union_bound ext px hc p time inc pos pr g
  rw [Nat.mul_pow,← Nat.mul_assoc _ (2^2)] at h
  have b := Nat.pow_le_pow_left h d
  rw [← Nat.pow_mul,Nat.mul_pow,show (R^2)^d=(R^d)^2 from Nat.pow_right_comm ..] at b
  have f := Nat.le_trans b (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left u 2))
  change z^((2*(2*d)-3)*d) ≤ _ * ((2^N*z)^w)^2 at f
  have a : (2*(2*d)-3)*d=d+2*w := by
    unfold w
    rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm d (2*d),Nat.mul_assoc]
    have := Nat.mul_le_mul_left (2*d) pd
    omega
  rw [a,Nat.pow_add,← Nat.pow_mul (2^N*z),Nat.mul_comm w 2,Nat.mul_pow (2^N),← Nat.mul_assoc _ ((2^N)^(2*w))] at f
  exact Nat.le_of_mul_le_mul_right f (Nat.pow_pos (value_pos c px 0))


def rate (d K : Nat) := (2*K+2)+4*(d-1)

theorem budget_bound (d K N : Nat) :
    budget d K N ≤ (2^((N+1)*rate d K))^d := by
  have a : (3^(N+1))^K*2^2 ≤ 2^((N+1)*(2*K+2)) := by
    have u := Nat.pow_le_pow_left (Nat.pow_le_pow_left
      (by decide : 3≤2^2) (N+1)) K
    have g := Nat.mul_le_mul u (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 2≤(N+1)*2))
    rw [← Nat.pow_mul (2^2),← Nat.pow_mul 2,← Nat.pow_add,← Nat.mul_assoc 2, Nat.mul_comm 2 (N+1),Nat.mul_assoc (N+1) 2,← Nat.mul_add] at g
    exact g
  have b : (2^N)^(2*((d-1)*(2*d))) ≤ (2^((N+1)*(4*(d-1))))^d := by
    rw [← Nat.pow_mul,← Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ N))
    exact Nat.le_of_eq (by rw [Nat.succ_eq_add_one,show 4=2*2 by decide]; ac_rfl)
  unfold budget
  apply Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left a d) b)
  rw [← Nat.mul_pow,← Nat.pow_add,← Nat.mul_add,rate]
  exact Nat.le_refl _

def SparseWindow (d c x N : Nat) :=
  ∀ p : Fin (2*d) → Nat, (∀ i, p i≤N) →
    (∀ i j, i.val<j.val → p i<p j) → (∀ i, 0<kick c x (p i)) →
    ¬∀ i, Cheap d (value c x (p i))

theorem log_window (ext : MovingBound (2*d) K) (hc : c≤1) (pd : 0<d)
    (large : 2^((N+1)*rate d K)<x) : SparseWindow d c x N := by
  intro p h a g l
  have f := sparse ext (Nat.lt_trans (Nat.two_pow_pos _) large) hc pd p h a g l
  have b := (Nat.pow_le_pow_iff_left (Nat.ne_of_gt pd)).mp
    (Nat.le_trans f (budget_bound d K N))
  have z : x≤(c+1)*x := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [value,run] at b
  omega

theorem escape (ext : MovingBound (2*d) K) (pd : 0<d) (e : Escapes x) (N : Nat) :
    ∃ B, ∀ i≥B, SparseWindow d 0 (run x i) N ∧ SparseWindow d 1 (run x i) N := by
  obtain ⟨B,h⟩ := e.eventually (2^((N+1)*rate d K)+1)
  exact ⟨B,fun i l => ⟨log_window ext (by decide) pd (h i l),
    log_window ext (by decide) pd (h i l)⟩⟩

end Collatz.Moving
