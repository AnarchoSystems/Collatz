/-!
# Amortized register time

The potential `w*n + B*w^2` pays for a link of cost `n` when the
valuation `w` drops. On the other links, a bound on `n` pays for the
time and the possible increase in potential. Summing the link bounds
leaves only the initial and final potentials.
-/

namespace Collatz.Polymaps.RegisterTime

def potential (B w n : Nat) : Nat := w * n + B * w ^ 2

def costFactor (B : Nat) : Nat := 1 + 2 * B + 3 * B ^ 2 + B ^ 3

structure Link (A B h w n w' n' : Nat) : Prop where
  length_pos : 1 ≤ n
  valuation_le_length : w ≤ n
  length_increment : n' ≤ n + B
  valuation_increment : w' ≤ w + B
  drops_or_bounded : w' < w ∨ n ≤ A * h

private theorem potential_mono {B w n w' n' : Nat} (hw : w ≤ w') (hn : n ≤ n') :
    potential B w n ≤ potential B w' n' :=
  Nat.add_le_add (Nat.mul_le_mul hw hn) (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hw _))

private theorem drop_bound {B w n w' n' : Nat} (hw : w' < w) (hn : n' ≤ n + B) :
    n + potential B w' n' ≤ potential B w n := by
  calc
    n + potential B w' n' ≤ n + potential B w' (n + B) :=
      Nat.add_le_add_left (potential_mono (Nat.le_refl w') hn) n
    _ = (w' + 1) * n + B * (w' * (w' + 1)) := by
      simp only [potential, Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      ac_rfl
    _ ≤ potential B w n := by
      unfold potential
      rw [Nat.pow_two]
      exact Nat.add_le_add (Nat.mul_le_mul_right n hw)
        (Nat.mul_le_mul_left B (Nat.mul_le_mul (Nat.le_of_lt hw) hw))

private theorem bounded_link_cost {B w n w' n' : Nat} (hn : 1 ≤ n) (hw : w ≤ n)
    (hn' : n' ≤ n + B) (hw' : w' ≤ w + B) :
    n + potential B w' n' ≤ costFactor B * n + potential B w n := by
  calc
    n + potential B w' n' ≤ n + potential B (w + B) (n + B) :=
      Nat.add_le_add_left (potential_mono hw' hn') n
    _ = ((1 + B) * n + (B + 2 * B ^ 2) * w + (B ^ 2 + B ^ 3)) + potential B w n := by
      simp only [potential, Nat.pow_succ B 2, Nat.pow_two, Nat.two_mul, Nat.mul_add,
        Nat.add_mul, Nat.one_mul]
      ac_rfl
    _ ≤ ((1 + B) * n + (B + 2 * B ^ 2) * n + (B ^ 2 + B ^ 3) * n) + potential B w n :=
      Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw) _)
          (Nat.le_mul_of_pos_right _ hn)) _
    _ = costFactor B * n + potential B w n := by
      simp only [costFactor, Nat.two_mul, Nat.add_mul, Nat.one_mul, show (3 : Nat) = 2 + 1 by rfl]
      ac_rfl

theorem link_bound {A B h w n w' n' : Nat} (hl : Link A B h w n w' n') :
    n + potential B w' n' ≤ costFactor B * A * h + potential B w n := by
  rcases hl.drops_or_bounded with hdrop | hbound
  · exact Nat.le_trans (drop_bound hdrop hl.length_increment) (Nat.le_add_left _ _)
  · rw [Nat.mul_assoc]
    exact Nat.le_trans
      (bounded_link_cost hl.length_pos hl.valuation_le_length hl.length_increment
        hl.valuation_increment)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hbound) _)

/-- Sum a sequence over indices strictly below the second argument. -/
def sumFirst (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => sumFirst f t + f t

theorem trace_bound (A B : Nat) (w n h : Nat → Nat) (t : Nat)
    (links : ∀ i, i < t → Link A B (h i) (w i) (n i) (w (i + 1)) (n (i + 1))) :
    sumFirst n t + potential B (w t) (n t) ≤
      costFactor B * A * sumFirst h t + potential B (w 0) (n 0) := by
  induction t with
  | zero => simp [sumFirst]
  | succ t ih =>
    have hprefix := ih (fun i hi => links i (by omega))
    have hlast := link_bound (links t (Nat.lt_succ_self t))
    simp only [sumFirst, Nat.mul_add]
    omega

theorem closed_lap_bound (A B : Nat) (w n h : Nat → Nat) (t : Nat)
    (links : ∀ i, i < t → Link A B (h i) (w i) (n i) (w (i + 1)) (n (i + 1)))
    (hw : w t = w 0) (hn : n t = n 0) :
    sumFirst n t ≤ costFactor B * A * sumFirst h t := by
  have ht := trace_bound A B w n h t links
  rw [hw, hn] at ht
  exact Nat.le_of_add_le_add_right ht

/-- A nonzero integer mismatch after clearing the payload ratio forces
the source payload below the total magnitude of the signed corrections.
Here R is the whole power of two removed along the word. -/
theorem mismatch {u v R A D p q : Nat} {s t c : Int}
    (word : (R : Int) * (v + t) = A * (u + s) + D * c)
    (ratio : q*v = p*u) (hne : R*p ≠ q*A) :
    u ≤ q * (A*s.natAbs + D*c.natAbs + R*t.natAbs) := by
  have hr : (q : Int) * v = (p : Int) * u := by exact_mod_cast ratio
  have hd : (R : Int)*p - (q : Int)*A ≠ 0 := by
    have hm : (R : Int)*p ≠ (q : Int)*A := by exact_mod_cast hne
    omega
  have he : ((R : Int)*p - (q : Int)*A)*u = q*(A*s+D*c-R*t) := by grind
  have ha := congrArg Int.natAbs he
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at ha
  apply Nat.le_trans (Nat.le_mul_of_pos_left u (Int.natAbs_pos.mpr hd))
  rw [ha]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Int.natAbs_sub_le ..)
  apply Nat.le_trans (Nat.add_le_add_right (Int.natAbs_add_le ..) _)
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Nat.le_refl]

theorem mismatch_bits {u q k h E j b : Nat} (hu : 0 < u) (hh : 0 < h)
    (hq : q ≤ 2^b) (hE : E ≤ k*h+2*j+b)
    (hc : u ≤ q * (3 * 2^(k*h+j+E))) :
    u.log2 + 1 ≤ (2*k+3*j+2*b+3)*h := by
  apply (Nat.log2_lt (Nat.ne_of_gt hu)).mpr
  calc
    u ≤ 2^b * (3 * 2^(k*h+j+E)) := Nat.le_trans hc (Nat.mul_le_mul_right _ hq)
    _ < 2^b * (2^2 * 2^(k*h+j+E)) := by
      exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right (by decide)
        (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))
    _ = 2^(b+(2+(k*h+j+E))) := by simp only [Nat.pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have := Nat.le_mul_of_pos_right (3*j+2*b+3) hh
      rw [show 2*k+3*j+2*b+3 = 2*k+(3*j+2*b+3) by omega, Nat.add_mul, Nat.mul_assoc]
      omega

/-- The exact branch uses the divisibility argument of ExactBudget.link
(#69). The three magnitude bounds are for the composed signed word. -/
theorem word_link {u v E A D p q k h j B w w' : Nat} {s t c : Int}
    (hu : 0 < u) (hh : 0 < h) (he : 0 < E) (ho : Nat.Coprime 2 A)
    (word : (2 : Int)^E * (v + t) = A * (u + s) + D * c)
    (ratio : q*v = p*u) (hqpos : 0 < q) (hq : q ≤ 2^B)
    (hE : E ≤ k*h+2*j+B)
    (hs : A*s.natAbs ≤ 2^(k*h+j+E)) (hc : D*c.natAbs ≤ 2^(k*h+j+E))
    (ht : 2^E*t.natAbs ≤ 2^(k*h+j+E))
    (huval : ∀ l, 2^l ∣ u → l ≤ w) (hvval : 2^w' ∣ v)
    (hw : w ≤ u.log2+1) (hw' : w' ≤ w+B) (hn' : v.log2+1 ≤ u.log2+1+B) :
    Link (2*k+3*j+2*B+3) B h w (u.log2+1) w' (v.log2+1) := by
  refine ⟨by omega, hw, hn', hw', ?_⟩
  by_cases eq : 2^E*p = q*A
  · left
    have hex : 2^E*v = A*u := by
      apply Nat.eq_of_mul_eq_mul_left hqpos
      calc
        q*(2^E*v) = 2^E*(q*v) := by ac_rfl
        _ = q*(A*u) := by rw [ratio, ← Nat.mul_assoc, eq, Nat.mul_assoc]
    have hd : 2^(E+w') ∣ u := by
      apply (ho.pow_left (E+w')).dvd_of_dvd_mul_left
      rw [← hex, Nat.pow_add]
      exact Nat.mul_dvd_mul_left _ hvval
    have := huval _ hd
    omega
  · right
    apply mismatch_bits hu hh hq hE
    have hm := mismatch (R:=2^E) (by simpa using word) ratio eq
    exact Nat.le_trans hm (Nat.mul_le_mul_left q (by omega))

end Collatz.Polymaps.RegisterTime
