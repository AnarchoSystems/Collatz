import Collatz.Core
import Collatz.Mirror

/-! Reflection of a minus colouring into a finite plus graph. -/
namespace Collatz.Reflection

/-- Stop at the first vertex strictly above H. -/
inductive Exit (H : Nat) (P : Nat → Prop) : Nat → Prop where
  | stop {x} : H < x → P x → Exit H P x
  | more {x} : x ≤ H → Exit H P (step x) → Exit H P x

variable {H : Nat} {P : Nat → Prop}

theorem inside {x} (h : x ≤ H) : Exit H P x ↔ Exit H P (step x) := by
  constructor
  · intro w
    cases w with
    | stop l _ => omega
    | more _ e => exact e
  · exact .more h

theorem outside {x} (h : H < x) : Exit H P x ↔ P x := by
  constructor
  · intro w
    cases w with
    | stop _ p => exact p
    | more l _ => omega
  · exact .stop h

theorem base (h : 2 ≤ H) : ¬ Exit H P 1 := by
  suffices ∀ x, Exit H P x → x ≠ 1 ∧ x ≠ 2 from fun e => (this 1 e).1 rfl
  intro x e
  induction e with
  | stop l _ => omega
  | @more x _ _ ih =>
    constructor
    · rintro rfl; exact ih.2 rfl
    · rintro rfl; exact ih.1 rfl

def label (D : Nat) (f : Nat → Prop) (x : Nat) := ∃ y, 0 < y ∧ y < D ∧ D ∣ x+y ∧ f y

theorem read_label {D x y : Nat} (f : Nat → Prop) (p : 0 < y) (l : y < D)
    (e : D ∣ x+y) : label D f x ↔ f y := by
  refine ⟨?_,fun h => ⟨y,p,l,e,h⟩⟩
  rintro ⟨v,_,b,d,h⟩
  obtain ⟨i,hi⟩ := d
  obtain ⟨j,hj⟩ := e
  have : i = j := by
    rcases Nat.lt_trichotomy i j with a|a|a
    · have w := Nat.mul_le_mul_left D (show i+1 ≤ j from a)
      rw [Nat.mul_add,Nat.mul_one] at w
      omega
    · exact a
    · have w := Nat.mul_le_mul_left D (show j+1 ≤ i from a)
      rw [Nat.mul_add,Nat.mul_one] at w
      omega
  subst j
  rwa [show y=v by omega]

theorem pair {x y : Nat} (d : 2 ∣ x+y) :
    (2*(step x + Mirror.step y) = x+y ∧ 2*Mirror.step y = y) ∨
    (2*(step x + Mirror.step y) = 3*(x+y) ∧ 2*Mirror.step y + 1 = 3*y) := by
  unfold step Mirror.step
  split <;> split <;> omega

/-- The reflected pair stays distinguishable until the plus coordinate
exits. Each odd step spends one unit of the ratio bound. -/
theorem follow {R B L : Nat} (size : 2*R ≤ 6*H)
    (time : (R+1)*R+B < L)
    (f : Nat → Prop) (inv : ∀ n, 0<n → (f n ↔ f (Mirror.step n)))
    (r t a x y : Nat) (p : 0 < y)
    (len : r+t=L) (div : 2^r*(R+1) ∣ x+y)
    (cost : a*(x+y)+6*H*y ≤ R*(x+y))
    (elapsed : t+y ≤ (R+1)*a+B) (small : x+y ≤ 6*H) :
    Exit H (label (R+1) f) x ↔ f y := by
  induction r generalizing t a x y with
  | zero =>
    have u := Nat.le_of_mul_le_mul_right (show a*(x+y) ≤ R*(x+y) by omega)
      (show 0<x+y by omega)
    have := Nat.mul_le_mul_left (R+1) u
    omega
  | succ r ih =>
    have b : y ≤ R := by
      have u := Nat.mul_le_mul_left R small
      rw [Nat.mul_comm R (6*H)] at u
      exact Nat.le_of_mul_le_mul_left (by omega : 6*H*y ≤ 6*H*R) (by omega)
    by_cases h : H < x
    · rw [outside h]
      exact read_label f p (by omega) (Nat.dvd_trans (Nat.dvd_mul_left ..) div)
    have c : y ≤ x := by
      have u := Nat.mul_le_mul_right y size
      rw [Nat.mul_assoc] at u
      rw [Nat.mul_add R x] at cost
      exact Nat.le_of_mul_le_mul_left (by omega : R*y ≤ R*x) (by omega)
    have e : 2*(2^r*(R+1)) ∣ x+y := by rwa [Nat.pow_succ',Nat.mul_assoc] at div
    have d := Nat.dvd_trans (Nat.dvd_mul_right ..) e
    rw [inside (Nat.le_of_not_gt h),inv y p]
    rcases pair d with ⟨eq,w⟩|⟨eq,w⟩
    · apply ih (t+1) a _ _ (by omega) (by omega) _ _ (by omega) (by omega)
      · exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) (by rwa [eq])
      · refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0<2)
        rw [Nat.mul_add,Nat.mul_left_comm 2 a,Nat.mul_left_comm 2 (6*H),
          Nat.mul_left_comm 2 R,eq,w]
        exact cost
    · apply ih (t+1) (a+1) _ _ (by omega) (by omega) _ _ _ (by omega)
      · apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2)
        rw [eq]
        exact Nat.dvd_trans e (Nat.dvd_mul_left ..)
      · refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0<2)
        rw [Nat.mul_add,Nat.mul_left_comm 2 (a+1),Nat.mul_left_comm 2 (6*H),
          Nat.mul_left_comm 2 R,eq,Nat.add_mul,Nat.one_mul,Nat.mul_left_comm a 3,
          Nat.mul_left_comm R 3]
        have v := congrArg (fun z => 6*H*z) w
        rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (6*H) 3] at v
        omega
      · rw [Nat.mul_succ]
        omega

/-- One modulus works simultaneously for every invariant mirror colouring.
The equation at x ≤ K*M includes edges whose other endpoint exceeds K*M. -/
theorem reflect (B K : Nat) (k : 0 < K) :
    ∃ D : Nat, 0 < D ∧ ∀ M, 2*B+2 ≤ M → D ∣ M →
      ∀ f : Nat → Prop, (∀ n, 0<n → (f n ↔ f (Mirror.step n))) →
      ∃ g : Nat → Prop, ¬g 1 ∧ (∀ x, x ≤ K*M → (g x ↔ g (step x))) ∧
        ∀ y, 0<y → y≤B → (g (M-y) ↔ f y) := by
  let R := 6*K*B
  let L := (R+1)*R+B+1
  refine ⟨2^L*(R+1),Nat.mul_pos (Nat.pow_pos (by decide)) (by omega),?_⟩
  intro M big div f inv
  have hm : M ≤ K*M := Nat.le_mul_of_pos_left M k
  refine ⟨Exit (K*M) (label (R+1) f),base (by omega),fun _ h => inside h,?_⟩
  intro y p b
  have size : 2*R ≤ 6*(K*M) := by
    unfold R
    rw [← Nat.mul_assoc 6 K M,Nat.mul_left_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  apply follow (B:=B) (L:=L) size (by unfold L; omega) f inv L 0 0 _ _ p (by omega)
  · rwa [Nat.sub_add_cancel (by omega)]
  · rw [Nat.zero_mul,Nat.zero_add,Nat.sub_add_cancel (by omega)]
    unfold R
    rw [← Nat.mul_assoc 6 K M,Nat.mul_right_comm (6*K) M]
    exact Nat.mul_le_mul_right M (Nat.mul_le_mul_left _ b)
  · omega
  · omega

/-- This particular pattern includes both sides of a boundary. -/
theorem example_boundary (K : Nat) (k : 0 < K) :
    ∃ D : Nat, 0 < D ∧ ∀ M, 12 ≤ M → D ∣ M →
      ∃ g : Nat → Prop, ¬g 1 ∧ (∀ x, x ≤ K*M → (g x ↔ g (step x))) ∧
        g (M-5) ∧ ¬g (M-4) := by
  obtain ⟨D,p,h⟩ := reflect 5 K k
  refine ⟨D,p,fun M big d => ?_⟩
  have inv : ∀ n : Nat, 0<n → (¬ Mirror.ReachesOne n ↔ ¬ Mirror.ReachesOne (Mirror.step n)) := by
    intro n _
    apply not_congr
    refine ⟨?_,Mirror.ReachesOne.back⟩
    intro w
    cases w with
    | one => exact Mirror.ReachesOne.one
    | back u => exact u
  obtain ⟨g,b,e,t⟩ := h M big d _ inv
  exact ⟨g,b,e,(t 5 (by decide) (by decide)).2 Mirror.never_one,
    fun a => (t 4 (by decide) (by decide)).1 a (.back (.back .one))⟩

end Collatz.Reflection
