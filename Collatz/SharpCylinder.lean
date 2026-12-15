import Collatz.DiagonalProduct
import Collatz.Progressions

/-! Exact common divisibility bounds as the free cylinder index varies. -/
namespace Collatz.SharpCylinder

open DiagonalProduct Progressions

def Covers (D : Nat → Nat → Nat) (n m K : Nat) : Prop :=
  (∀ i ≤ n, DiagonalProduct.block (D i) (m+1) ∣ K) ∧
  (∀ j ≤ m, DiagonalProduct.block (fun i => D i j) (n+1) ∣ K)

def Free (f : Nat → Nat) : Prop :=
  ∀ d, Nat.Coprime d 6 → ∃ z, d ∣ f z

structure Link (D x y : Nat) : Prop where
  unit : Nat.Coprime D 6
  bound : Nat.gcd x y ∣ D
  transfer : D ∣ x ↔ D ∣ y

theorem Link.swap {D x y : Nat} (h : Link D x y) : Link D y x :=
  ⟨h.unit, by rw [Nat.gcd_comm]; exact h.bound, h.transfer.symm⟩

private theorem member {f : Nat → Nat} {i n : Nat} (hi : i < n) :
    f i ∣ DiagonalProduct.block f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [DiagonalProduct.block]
    by_cases h : i = n
    · rw [h]; exact Nat.dvd_mul_left ..
    exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

private theorem forceRow {f g : Nat → Nat → Nat} {D : Nat → Nat} {i n m K : Nat}
    (hi : i ≤ n) (free : Free (fun z => f z i))
    (link : ∀ j ≤ m, ∀ z, Link (D j) (f z i) (g z j))
    (h : ∀ z, Nat.gcd (DiagonalProduct.block (f z) (n+1)) (DiagonalProduct.block (g z) (m+1)) ∣ K) :
    DiagonalProduct.block D (m+1) ∣ K := by
  have units (b : Nat) (hb : b ≤ m+1) : Nat.Coprime (DiagonalProduct.block D b) 6 := by
    induction b with
    | zero => exact Nat.coprime_one_left _
    | succ b ih =>
      rw [DiagonalProduct.block]
      exact (ih (by omega)).mul_left (link b (by omega) 0).unit
  obtain ⟨z,hz⟩ := free _ (units (m+1) (by omega))
  apply Nat.dvd_trans _ (h z)
  exact Nat.dvd_gcd (Nat.dvd_trans hz (member (Nat.lt_succ_of_le hi)))
    (block_dvd fun j hj => (link j (by omega) z).transfer.mp (Nat.dvd_trans (member hj) hz))

theorem sharp {f g D : Nat → Nat → Nat} {n m K : Nat}
    (pos : ∀ z, 0 < DiagonalProduct.block (f z) (n+1))
    (left : ∀ i ≤ n, Free (fun z => f z i))
    (right : ∀ j ≤ m, Free (fun z => g z j))
    (link : ∀ i ≤ n, ∀ j ≤ m, ∀ z, Link (D i j) (f z i) (g z j)) :
    (∀ z, Nat.gcd (DiagonalProduct.block (f z) (n+1)) (DiagonalProduct.block (g z) (m+1)) ∣ K) ↔ Covers D n m K := by
  constructor
  · intro h
    exact ⟨fun i hi => forceRow hi (left i hi) (link i hi) h,
      fun j hj => forceRow (f := g) (g := f) hj (right j hj)
        (fun i hi z => (link i hi j hj z).swap) (fun z => by rw [Nat.gcd_comm]; exact h z)⟩
  · rintro ⟨rows,cols⟩ z
    apply pivot (pos z)
    · exact fun i hi => Nat.dvd_trans (block_dvd fun j hj =>
        (link i hi j (by omega) z).bound) (rows i hi)
    · exact fun j hj => Nat.dvd_trans (block_dvd fun i hi =>
        (link i (by omega) j hj z).bound) (cols j hj)

private theorem freeLine (x a : Nat) (unit : ∀ d, Nat.Coprime d 6 → Nat.Coprime d a) :
    Free (fun z => x + a*z) := by
  intro d hd
  have pd : 0 < d := by
    by_cases e : d = 0
    · simp [e] at hd
    omega
  obtain ⟨t,ht,e⟩ := period d a pd (unit d hd)
  cases t with
  | zero => omega
  | succ t =>
    rw [Nat.pow_succ'] at e
    refine ⟨a^t * (d*x-x), ?_⟩
    dsimp only
    rw [← Nat.mul_assoc]
    have h := (EqMod.refl (q := d) x).add (e.mul (EqMod.refl (d*x-x)))
    rw [Nat.one_mul, Nat.add_sub_of_le (Nat.le_mul_of_pos_left x pd)] at h
    exact Nat.dvd_of_mod_eq_zero (h.trans (show EqMod d (d*x) 0 by simp [EqMod]))

def delta (a b : Nat) := (a-b)+(b-a)

private theorem same {a b d : Nat} (h : d ∣ delta a b) : d ∣ a ↔ d ∣ b := by
  unfold delta at h
  rcases Nat.le_total a b with l|l
  · rw [Nat.sub_eq_zero_of_le l, Nat.zero_add] at h
    simpa only [Nat.sub_add_cancel l] using (Nat.dvd_add_right (c := a) h).symm
  rw [Nat.sub_eq_zero_of_le l, Nat.add_zero] at h
  simpa only [Nat.sub_add_cancel l] using (Nat.dvd_add_right (c := b) h)

private theorem distance {x y a b : Nat} (hx : x%2 = 1) (hy : y%3 ≠ 0)
    (ha : 0 < a) (hb : 0 < b) :
    Link (delta (3^a*x) (2^b*y)) x y := by
  let D := delta (3^a*x) (2^b*y)
  have two : Nat.Coprime D 2 := by
    apply unit2
    have no : ¬ 2 ∣ D := by
      intro h
      have u := (same h).mpr (Nat.dvd_mul_right_of_dvd
        (Nat.pow_dvd_pow 2 (show 1 ≤ b from hb)) y)
      have := ((by decide : Nat.Coprime 2 3).pow_right a).dvd_of_dvd_mul_left u
      omega
    omega
  have three : Nat.Coprime D 3 := by
    apply unit3
    intro h
    have u := (same (Nat.dvd_of_mod_eq_zero h)).mp (Nat.dvd_mul_right_of_dvd
      (Nat.pow_dvd_pow 3 (show 1 ≤ a from ha)) x)
    exact hy (Nat.mod_eq_zero_of_dvd
      (((by decide : Nat.Coprime 3 2).pow_right b).dvd_of_dvd_mul_left u))
  refine ⟨two.mul_right three, ?_, ?_⟩
  · have u := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left x y) (3^a)
    have v := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right x y) (2^b)
    exact Nat.dvd_add (Nat.dvd_sub u v) (Nat.dvd_sub v u)
  have e := same (Nat.dvd_refl (delta (3^a*x) (2^b*y)))
  exact ⟨fun h => (two.pow_right b).dvd_of_dvd_mul_left (e.mp (Nat.dvd_mul_left_of_dvd h _)),
    fun h => (three.pow_right a).dvd_of_dvd_mul_left (e.mpr (Nat.dvd_mul_left_of_dvd h _))⟩

/-- The two coordinates specify a cut and a copy of the parity word. -/
abbrev Site := Nat × Nat

def readAt (x k z : Nat) (p : Site) := run (x + 2^k*(p.2+z)) p.1

def rate (x k i : Nat) := 3^odds x i * 2^(k-i)

private theorem line (x k z : Nat) (p : Site) (h : p.1 ≤ k) :
    readAt x k z p = run x p.1 + rate x k p.1 * (p.2+z) := by
  unfold readAt rate
  rw [show 2^k = 2^p.1 * 2^(k-p.1) by rw [← Nat.pow_add, Nat.add_sub_of_le h],
    Nat.mul_assoc, affine, Nat.mul_assoc]

theorem freeSite (x k : Nat) (p : Site) (h : p.1 ≤ k) :
    Free (fun z => readAt x k z p) := by
  intro d hd
  obtain ⟨z,hz⟩ := freeLine (run x p.1 + rate x k p.1 * p.2) (rate x k p.1)
    (fun q hq => ((Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) hq).pow_right _).mul_right
      ((Nat.Coprime.coprime_dvd_right (by decide : 2 ∣ 6) hq).pow_right _)) d hd
  exact ⟨z, by dsimp only; rw [line x k z p h, Nat.mul_add, ← Nat.add_assoc]; exact hz⟩

def gap (x k : Nat) (p q : Site) :=
  delta (3^odds (run x p.1) (q.1-p.1) * readAt x k 0 p)
    (2^(q.1-p.1) * readAt x k 0 q)

private theorem forward {x k : Nat} {p q : Site} (lt : p.1 < q.1)
    (last : q.1 ≤ k) (odd : run x p.1 % 2 = 1) (z : Nat) :
    Link (gap x k p q) (readAt x k z p) (readAt x k z q) := by
  let t := q.1-p.1
  let a := odds (run x p.1) t
  have sum : p.1 + t = q.1 := by unfold t; omega
  have ht : 0 < t := by unfold t; omega
  have ha : 0 < a := by
    unfold a
    cases et : t with
    | zero => omega
    | succ t => rw [odds, odd]; omega
  have eq : odds x q.1 = odds x p.1 + a := by
    unfold a
    rw [← odds_add, sum]
  have balance : 3^a * rate x k p.1 = 2^t * rate x k q.1 := by
    unfold rate
    rw [eq, Nat.pow_add, show k-p.1 = t+(k-q.1) by omega, Nat.pow_add]
    ac_rfl
  have hp : p.1 ≤ k := by omega
  have l : readAt x k z p % 2 = 1 := by
    rw [line x k z p hp]
    have h : 2 ∣ rate x k p.1 * (p.2+z) := Nat.dvd_mul_right_of_dvd
      (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 (show 1 ≤ k-p.1 by omega)) _) _
    omega
  have r : readAt x k z q % 3 ≠ 0 := by
    have u : run x q.1 % 3 ≠ 0 := by
      rw [← sum, run_add]
      cases et : t with
      | zero => omega
      | succ t =>
        rw [run]
        apply avoid_three
        unfold step
        split <;> omega
    rw [line x k z q last]
    have h : 3 ∣ rate x k q.1 * (q.2+z) := Nat.dvd_mul_right_of_dvd
      (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (show 1 ≤ odds x q.1 by omega)) _) _
    omega
  have stable : gap x k p q = delta (3^a * readAt x k z p) (2^t * readAt x k z q) := by
    change delta (3^a * readAt x k 0 p) (2^t * readAt x k 0 q) = _
    rw [line x k 0 p hp, line x k 0 q last, line x k z p hp, line x k z q last,
      Nat.add_zero, Nat.add_zero, Nat.mul_add (rate x k p.1), Nat.mul_add (rate x k q.1),
      ← Nat.add_assoc, ← Nat.add_assoc, Nat.mul_add (3^a) (_ + _), Nat.mul_add (2^t) (_ + _),
      ← Nat.mul_assoc (3^a) (rate x k p.1), ← Nat.mul_assoc (2^t) (rate x k q.1), balance]
    unfold delta
    omega
  rw [stable]
  exact distance l r ha ht

def certificate (x k : Nat) (p q : Site) :=
  if p.1 < q.1 then gap x k p q else gap x k q p

def Valid (x k : Nat) (p q : Site) : Prop :=
  p.1 ≤ k ∧ q.1 ≤ k ∧ p.1 ≠ q.1 ∧ run x (min p.1 q.1) % 2 = 1

theorem certified {x k : Nat} {p q : Site} (h : Valid x k p q) (z : Nat) :
    Link (certificate x k p q) (readAt x k z p) (readAt x k z q) := by
  obtain ⟨hp,hq,ne,odd⟩ := h
  unfold certificate
  split
  · rename_i lt
    rw [Nat.min_eq_left (by omega)] at odd
    exact forward lt hq odd z
  · rw [Nat.min_eq_right (by omega)] at odd
    exact (forward (by omega : q.1 < p.1) hp odd z).swap

def product (x k z : Nat) (p : Nat → Site) (n : Nat) :=
  DiagonalProduct.block (fun i => readAt x k z (p i)) (n+1)

/-- For arbitrary copies and cuts, including two lists on a single trajectory.
Each cross pair must have different times and an odd earlier input. -/
theorem exact_bound {x k n m K : Nat} {p q : Nat → Site} (hx : 0 < x)
    (valid : ∀ i ≤ n, ∀ j ≤ m, Valid x k (p i) (q j)) :
    (∀ z, Nat.gcd (product x k z p n) (product x k z q m) ∣ K) ↔
      Covers (fun i j => certificate x k (p i) (q j)) n m K := by
  exact sharp (f := fun z i => readAt x k z (p i)) (g := fun z j => readAt x k z (q j))
    (fun z => block_pos (fun i => run_pos _ _ (by omega)) _)
    (fun i hi => freeSite _ _ _ (valid i hi 0 (Nat.zero_le _)).1)
    (fun j hj => freeSite _ _ _ (valid 0 (Nat.zero_le _) j hj).2.1)
    (fun i hi j hj => certified (valid i hi j hj))

/-- The diagonal certificates of the two staggered progressions. -/
theorem staggered {x t : Nat} (hx : x%2 = 1) (ht : 0 < t) (r n m K : Nat) :
    (∀ z, Nat.gcd (product x t z (fun i => (0,r*i)) n)
      (product x t z (fun j => (t,r*j)) m) ∣ K) ↔
    Covers (fun i j => delta (Moving.slope x t*x + stride x t r*i)
      (Moving.slope x t*x + Moving.offset 0 x t + stride x t r*j)) n m K := by
  rw [exact_bound (by omega : 0 < x) (by
    intro i _ j _
    simp [Valid, run, hx, Nat.ne_of_lt ht])]
  have eq (i j : Nat) : certificate x t (0,r*i) (t,r*j) =
      delta (Moving.slope x t*x + stride x t r*i)
        (Moving.slope x t*x + Moving.offset 0 x t + stride x t r*j) := by
    have e : 2^t * run x t = Moving.slope x t * x + Moving.offset 0 x t := by
      simpa [Moving.value, run] using Moving.affine 0 x t
    simp only [certificate, ite_eq_left ht, gap, readAt, Nat.sub_zero, Nat.add_zero, run,
      affine, stride, Moving.slope, Nat.mul_add, e]
    congr 1 <;> ac_rfl
  simp only [eq]

end Collatz.SharpCylinder
