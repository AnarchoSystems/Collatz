import Collatz.CylinderIncidence
import Collatz.WaveSupport

/-! A bound for the gcd of two products using each diagonal only once. -/
namespace Collatz.DiagonalProduct

def block (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => block f n * f n

theorem block_dvd {f g : Nat → Nat} {n : Nat} (h : ∀ i < n, f i ∣ g i) :
    block f n ∣ block g n := by
  induction n with
  | zero => exact Nat.dvd_refl _
  | succ n ih =>
    rw [block, block]
    exact Nat.mul_dvd_mul (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem clip (d : Nat) (f : Nat → Nat) (n : Nat) :
    Nat.gcd d (block f n) ∣ block (fun i => Nat.gcd d (f i)) n := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block, block]
    exact Nat.dvd_trans (Nat.gcd_mul_right_dvd_mul_gcd ..) (Nat.mul_dvd_mul_right ih _)

private def Chain (d : Nat) : Prop :=
  ∀ a b, a ∣ d → b ∣ d → a ∣ b ∨ b ∣ a

/-- It suffices to test divisors whose own divisors form a chain. -/
private theorem reduce {d K : Nat} (hd : 0 < d)
    (test : ∀ q, q ∣ d → Chain q → q ∣ K) : d ∣ K := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h : Chain d
    · exact test d (Nat.dvd_refl _) h
    unfold Chain at h
    simp only [Classical.not_forall, not_or] at h
    obtain ⟨a,b,ha,hb,ab,ba⟩ := h
    obtain ⟨r,er⟩ := Nat.lcm_dvd ha hb
    have hr : 0 < r := by
      by_cases z : r = 0
      · simp [z] at er; omega
      omega
    have small (x y : Nat) (hx : x ∣ Nat.lcm a b) (hy : y ∣ Nat.lcm a b)
        (bad : ¬ y ∣ x) : r*x ∣ K := by
      have l : 0 < Nat.lcm a b := Nat.pos_of_dvd_of_pos (Nat.lcm_dvd ha hb) hd
      have lt : x < Nat.lcm a b := by
        have := Nat.le_of_dvd l hx
        have ne : x ≠ Nat.lcm a b := fun e => bad (e.symm ▸ hy)
        omega
      have dv : r*x ∣ d := by rw [er, Nat.mul_comm (Nat.lcm a b)]; exact Nat.mul_dvd_mul_left _ hx
      apply ih _ _ (Nat.pos_of_dvd_of_pos dv hd)
      · exact fun q hq => test q (Nat.dvd_trans hq dv)
      · rw [er, Nat.mul_comm (Nat.lcm a b)]
        exact Nat.mul_lt_mul_of_pos_left lt hr
    have u := small a b (Nat.dvd_lcm_left ..) (Nat.dvd_lcm_right ..) ba
    have v := small b a (Nat.dvd_lcm_right ..) (Nat.dvd_lcm_left ..) ab
    rw [er, Nat.mul_comm, ← Nat.lcm_mul_left]
    exact Nat.lcm_dvd u v

private theorem peak {d : Nat} (h : Chain d) (f : Nat → Nat) (n : Nat) :
    ∃ i ≤ n, ∀ j ≤ n, Nat.gcd d (f j) ∣ Nat.gcd d (f i) := by
  induction n with
  | zero => exact ⟨0, by omega, fun j hj => by simp [show j = 0 by omega]⟩
  | succ n ih =>
    obtain ⟨i,hi,e⟩ := ih
    rcases h _ _ (Nat.gcd_dvd_left d (f i)) (Nat.gcd_dvd_left d (f (n+1))) with a|a
    · refine ⟨n+1, by omega, fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl|l
      · exact Nat.dvd_refl _
      exact Nat.dvd_trans (e j (by omega)) a
    · refine ⟨i, by omega, fun j hj => ?_⟩
      rcases Nat.eq_or_lt_of_le hj with rfl|l
      · exact a
      exact e j (by omega)

/-- A common multiple of every row product and every column product of
pairwise gcds covers even the gcd of the two full products. -/
theorem pivot {f g : Nat → Nat} {n m K : Nat} (pos : 0 < block f (n+1))
    (rows : ∀ i ≤ n, block (fun j => Nat.gcd (f i) (g j)) (m+1) ∣ K)
    (cols : ∀ j ≤ m, block (fun i => Nat.gcd (f i) (g j)) (n+1) ∣ K) :
    Nat.gcd (block f (n+1)) (block g (m+1)) ∣ K := by
  apply reduce (Nat.gcd_pos_of_pos_left _ pos)
  intro q hq h
  obtain ⟨i,hi,a⟩ := peak h f n
  obtain ⟨j,hj,b⟩ := peak h g m
  rcases h _ _ (Nat.gcd_dvd_left q (f i)) (Nat.gcd_dvd_left q (g j)) with l|l
  · have u := clip q f (n+1)
    rw [Nat.gcd_eq_left (Nat.dvd_trans hq (Nat.gcd_dvd_left ..))] at u
    apply Nat.dvd_trans u
    apply Nat.dvd_trans _ (cols j hj)
    exact block_dvd fun k hk => Nat.dvd_gcd (Nat.gcd_dvd_right ..)
      (Nat.dvd_trans (a k (by omega)) (Nat.dvd_trans l (Nat.gcd_dvd_right ..)))
  · have u := clip q g (m+1)
    rw [Nat.gcd_eq_left (Nat.dvd_trans hq (Nat.gcd_dvd_right ..))] at u
    apply Nat.dvd_trans u
    apply Nat.dvd_trans _ (rows i hi)
    exact block_dvd fun k hk => Nat.dvd_gcd
      (Nat.dvd_trans (b k (by omega)) (Nat.dvd_trans l (Nat.gcd_dvd_right ..)))
      (Nat.gcd_dvd_right ..)

private theorem split (f : Nat → Nat) (a b : Nat) :
    block f (a+b) = block f a * block (fun i => f (a+i)) b := by
  induction b with
  | zero => simp [block]
  | succ b ih => rw [← Nat.add_assoc, block, ih, block, Nat.mul_assoc]

private theorem interval (f : Nat → Nat) {a b n : Nat} (h : a+b ≤ n) :
    block (fun i => f (a+i)) b ∣ block f n := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [split f (a+b), split f a b]
  exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _

private theorem flip (f : Nat → Nat) (n : Nat) :
    block (fun i => f (n-i)) (n+1) = block f (n+1) := by
  induction n generalizing f with
  | zero => simp [block]
  | succ n ih =>
    rw [block, Nat.sub_self]
    have u : block (fun i => f (n+1-i)) (n+1) =
        block (fun i => f (1+(n-i))) (n+1) := by
      apply Nat.dvd_antisymm <;> apply block_dvd <;> intro i hi <;>
        simp [show n+1-i = 1+(n-i) by omega]
    rw [u, ih (fun j => f (1+j)), Nat.mul_comm, Nat.add_comm (n+1) 1, split f 1]
    simp [block]

theorem diagonals {f g D : Nat → Nat} {n m : Nat} (pos : 0 < block f (n+1))
    (pair : ∀ i ≤ n, ∀ j ≤ m, Nat.gcd (f i) (g j) ∣ D (n-i+j)) :
    Nat.gcd (block f (n+1)) (block g (m+1)) ∣ block D (n+m+1) := by
  apply pivot pos
  · intro i hi
    apply Nat.dvd_trans _ (interval D (a := n-i) (b := m+1) (by omega))
    exact block_dvd fun j hj => pair i hi j (by omega)
  · intro j hj
    apply Nat.dvd_trans _ (interval D (a := j) (b := n+1) (by omega))
    rw [← flip (fun i => D (j+i)) n]
    apply block_dvd
    intro i hi
    rw [Nat.add_comm j]
    exact pair i (by omega) j hj

/-- Absolute value of C + B(h-n), using a shifted natural index. -/
def factor (C B n h : Nat) : Nat :=
  (C + B*h - B*n) + (B*n - (C + B*h))

theorem factor_pos {C B : Nat} (hc : 0 < C) (hb : C < B) (n h : Nat) :
    0 < factor C B n h := by
  unfold factor
  by_cases e : n ≤ h
  · have := Nat.mul_le_mul_left B e
    omega
  · have u := Nat.mul_le_mul_left B (show h+1 ≤ n by omega)
    rw [Nat.mul_add, Nat.mul_one] at u
    omega

private theorem factor_dvd {C B a d i j n : Nat} (hi : i ≤ n)
    (left : d ∣ a + B*i) (right : d ∣ a + C + B*j) :
    d ∣ factor C B n (n-i+j) := by
  unfold factor
  have u := Nat.dvd_sub right left
  have v := Nat.dvd_sub left right
  have e : B*(n-i+j) + B*i = B*n + B*j := by
    rw [← Nat.mul_add, show n-i+j+i=n+j by omega, Nat.mul_add]
  rw [show C+B*(n-i+j)-B*n = a+C+B*j-(a+B*i) by omega,
      show B*n-(C+B*(n-i+j)) = a+B*i-(a+C+B*j) by omega]
  exact Nat.dvd_add u v

def stride (x t r : Nat) := Moving.slope x t * (2^t*r)

theorem stride_gt {r : Nat} (hr : 0 < r) (x t : Nat) :
    Moving.offset 0 x t < stride x t r := by
  have a := CylinderIncidence.offset_ratio x t
  have h : 0 < Moving.slope x t := Nat.pow_pos (by decide : 0 < 3)
  unfold stride
  rw [← Nat.mul_assoc, Nat.mul_comm (Moving.slope x t)]
  exact Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ hr)

theorem offset_pos {x t : Nat} (hx : x%2 = 1) (ht : 0 < t) :
    0 < Moving.offset 0 x t := by
  have h := Moving.ordered (c := 0) (x := x) ht
    (by simp [Moving.kick, run, hx])
  simp [Moving.offset, Moving.slope, odds] at h
  exact h

theorem block_pos {f : Nat → Nat} (p : ∀ i, 0 < f i) (n : Nat) :
    0 < block f n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (p n)

/-- Rows of cylinder representatives and their t-step images.
Every signed index gap is paid for just once, even at 2 and 3. -/
theorem cylinder {x : Nat} (hx : 0 < x) (t r n m : Nat) :
    Nat.gcd (block (fun i => x + 2^t*r*i) (n+1))
      (block (fun j => run (x + 2^t*r*j) t) (m+1)) ∣
    block (factor (Moving.offset 0 x t) (stride x t r) n) (n+m+1) := by
  apply diagonals (block_pos (fun i => by omega) _)
  intro i hi j _
  apply factor_dvd (a := Moving.slope x t * x) hi
  · unfold stride
    rw [Nat.mul_assoc (Moving.slope x t), ← Nat.mul_add]
    exact Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left ..) _
  · have e : 2^t * run x t = Moving.slope x t * x + Moving.offset 0 x t := by
      simpa [Moving.value, run] using Moving.affine 0 x t
    rw [← e, stride, Nat.mul_assoc (2^t) r j, affine]
    have u := Nat.dvd_mul_left_of_dvd
      (Nat.gcd_dvd_right (x + 2^t*r*i) (run x t + 3^odds x t * (r*j))) (2^t)
    rw [Nat.mul_add, Nat.mul_left_comm (2^t), ← Nat.mul_assoc (2^t), ← Nat.mul_assoc (3^_) (2^t*r)] at u
    exact u

theorem cylinder_bound {x t r : Nat} (hx : x%2 = 1) (ht : 0 < t) (hr : 0 < r)
    (n m : Nat) :
    Nat.gcd (block (fun i => x + 2^t*r*i) (n+1))
      (block (fun j => run (x + 2^t*r*j) t) (m+1)) ≤
    block (factor (Moving.offset 0 x t) (stride x t r) n) (n+m+1) :=
  Nat.le_of_dvd (block_pos (factor_pos (offset_pos hx ht) (stride_gt hr x t) n) _)
    (cylinder (by omega) t r n m)

/-- For alternating positions a diagonal corresponds to an odd distance,
with the two orientations meeting between the central diagonals. -/
def oddGap (n h : Nat) := (2*h+1 - 2*n) + (2*n - (2*h+1))

def powerGap (d : Nat) := 3^d - 2^d

theorem alternating {x k a n m : Nat} (hx : 0 < x) (start : x+1=2^k*a)
    (hn : 2*n ≤ k) (hm : 2*m+1 ≤ k) :
    Nat.gcd (block (fun i => run x (2*i)) (n+1))
      (block (fun j => run x (2*j+1)) (m+1)) ∣
    block (fun h => powerGap (oddGap n h)) (n+m+1) := by
  apply diagonals (block_pos (fun i => run_pos _ _ hx) _)
  intro i hi j hj
  unfold oddGap powerGap
  by_cases e : 2*i < 2*j+1
  · rw [show 2*(n-i+j)+1-2*n+(2*n-(2*(n-i+j)+1))=2*j+1-2*i by omega]
    exact Waves.shared_gap start e (by omega) (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  · rw [show 2*(n-i+j)+1-2*n+(2*n-(2*(n-i+j)+1))=2*i-(2*j+1) by omega]
    exact Waves.shared_gap start (by omega : 2*j+1 < 2*i) (by omega)
      (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)

/-- An even order of 3/2 modulo d precludes d dividing any odd gap.
Here we use the exact finite coprimality test, which also handles composite d. -/
theorem separated {x k a n m d : Nat} (hx : 0 < x) (start : x+1=2^k*a)
    (hn : 2*n ≤ k) (hm : 2*m+1 ≤ k)
    (avoid : ∀ i, 2*i+1 ≤ k → Nat.Coprime d (powerGap (2*i+1))) :
    Nat.Coprime d (Nat.gcd (block (fun i => run x (2*i)) (n+1))
      (block (fun j => run x (2*j+1)) (m+1))) := by
  apply Nat.Coprime.coprime_dvd_right (alternating hx start hn hm)
  suffices ∀ b ≤ n+m+1, Nat.Coprime d (block (fun h => powerGap (oddGap n h)) b) from
    this _ (by omega)
  intro b
  induction b with
  | zero => simp [block]
  | succ b ih =>
    intro h
    rw [block]
    apply Nat.Coprime.mul_right (ih (by omega))
    unfold oddGap
    by_cases e : n ≤ b
    · rw [show 2*b+1-2*n+(2*n-(2*b+1))=2*(b-n)+1 by omega]
      exact avoid _ (by omega)
    · rw [show 2*b+1-2*n+(2*n-(2*b+1))=2*(n-b-1)+1 by omega]
      exact avoid _ (by omega)

end Collatz.DiagonalProduct
