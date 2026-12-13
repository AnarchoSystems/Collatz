import obstructions.observations.Record
import Collatz.Centered

namespace Collatz.Observation

def roof (x : Nat) := 2^(x.log2+1)
def Full (x : Nat) := ∀ t, Liftable x t
def Below (x : Nat) := ∀ t, 2^t*run x t ≤ 3^odds x t*roof x

variable {x : Nat}

theorem Full.tail (p : 0<x) (f : Full x) (i : Nat) : Full (run x i) := by
  intro t
  apply (window_iff (run_pos x i p)).mpr
  intro j s h
  rw [← run_add]
  exact (window_iff p).mp (f (i+t)) _ _ (by omega)

theorem Full.escape (p : 0<x) (f : Full x) : Escapes x :=
  (eventually_liftable_iff p).mp fun t => ⟨0,fun i _ => f.tail p i t⟩

theorem over_clock (p : 0<x) (s : Nat) :
    Over x s ↔ 3^odds x s*roof x < 2^clock x s := by
  unfold Over roof
  rw [clock_eq p, Nat.pow_add 2 _ (jump x s), Nat.pow_succ, Nat.mul_comm (3^_),
    Nat.mul_assoc]
  exact ⟨fun h => Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos _),
    Nat.lt_of_mul_lt_mul_left⟩

/-- A single strict overshoot is eventually visible in the binary heights. -/
theorem detect (p : 0<x) (t : Nat)
    (h : 3^odds x t*roof x < 2^t*run x t) : ∃ s≥t, Over x s := by
  let B := 3^odds x t*roof x
  obtain ⟨k,d,l,c⟩ := Windows.ratio B
  unfold Windows.Close at c
  have large : 3^odds x t ≤ 3^d := by
    have q := Nat.mul_le_mul_left B l
    rw [Nat.mul_succ] at q
    rw [Nat.add_mul,Nat.one_mul] at c
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) (show B≤3^d by omega)
  have m := (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp large
  obtain ⟨u,e⟩ := Maximal.attain (d-odds x t) _ (run_pos x t p)
  have a : odds x (t+u)=d := by rw [odds_add,e]; omega
  have q : roof x*2^k ≤ 2^(t+u)*run x (t+u) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<3) : 0<3^odds x t)
    obtain ⟨r,g,_⟩ := cycle_eq (run x t) u
    calc
      _ = B*2^k := by unfold B; ac_rfl
      _ ≤ (B+1)*3^d := c
      _ ≤ (2^t*run x t)*3^d := Nat.mul_le_mul_right _ h
      _ = 3^odds x t*(2^t*(3^odds (run x t) u*run x t)) := by
        rw [← a, odds_add,Nat.pow_add]; ac_rfl
      _ ≤ _ := by
        rw [Nat.pow_add,run_add,Nat.mul_assoc (2^t),g]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  have b : 2^(x.log2+1+k) < 2^(clock x (t+u)+1) := by
    rw [Nat.pow_add,clock,Nat.add_assoc (t+u),Nat.pow_add 2 (t+u)]
    exact Nat.lt_of_le_of_lt q (Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (Nat.two_pow_pos _))
  have v := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp b
  refine ⟨t+u,by omega,(over_clock p _).mpr ?_⟩
  rw [a,Nat.mul_comm]
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left l (show 0<roof x from Nat.two_pow_pos _))
  unfold roof
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem full_iff (p : 0<x) : Full x ↔ ∀ i, Below (run x i) := by
  constructor
  · intro f i t
    apply Nat.le_of_not_gt
    intro h
    obtain ⟨s,_,o⟩ := detect (run_pos x i p) t h
    exact (window_iff p).mp (f (i+s)) i s (Nat.le_refl _) o
  intro h t
  apply (window_iff p).mpr
  intro i s _ o
  have v := (over_clock (run_pos x i p) s).mp o
  rw [clock,Nat.pow_add] at v
  exact Nat.not_lt_of_ge (h i s) (Nat.lt_of_lt_of_le v
    (Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt (run_pos _ s (run_pos x i p))))))


theorem shifted_lower (x t : Nat) :
    3^odds x t*(x+1) ≤ 2^t*(run x t+1) := by
  induction t generalizing x with
  | zero => simp [run,odds]
  | succ t ih =>
    have h : 3^(x%2)*(x+1) ≤ 2*(step x+1) := by
      unfold step; split
      · rename_i e; rw [e]; omega
      rw [show x%2=1 by omega]; omega
    rw [odds,run,Nat.pow_add,Nat.pow_succ',Nat.mul_comm (3^(x%2)),Nat.mul_assoc,
      Nat.mul_assoc 2]
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) (by
      rw [Nat.mul_left_comm]; exact Nat.mul_le_mul_left 2 (ih _))

theorem Below.buffer (e : Escapes x) (h : Below x) (t : Nat) :
    2^t*(run x t+1) ≤ 3^odds x t*roof x := by
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨s,a⟩ := multiplier_diverges _ (e.tail t) (2^t)
  have g := a s (Nat.le_refl _)
  rw [← Nat.pow_add] at g
  have v := Nat.mul_le_mul_left (3^odds (run x t) s) l
  rw [Nat.mul_succ] at v
  have y : 3^odds (run x t) s*(2^t*(run x t+1)) ≤ 2^(t+s)*(run x (t+s)+1) := by
    rw [Nat.mul_left_comm,Nat.pow_add,Nat.mul_assoc (2^t),run_add]
    exact Nat.mul_le_mul_left _ (shifted_lower _ _)
  have w := Nat.le_trans v y
  rw [← Nat.mul_assoc,Nat.mul_comm (3^odds (run x t) s),← Nat.pow_add,
    ← odds_add,Nat.mul_succ] at w
  have := h (t+s)
  omega

theorem Below.strict (e : Escapes x) (h : Below x) (t : Nat) :
    2^t*(run x t+1) < 3^odds x t*roof x := by
  let s := x.log2+1+1
  have v := h.buffer e (t+s)
  have ne : 2^(t+s)*(run x (t+s)+1) ≠ 3^odds x (t+s)*roof x := by
    intro eq
    have d : 2^s ∣ 3^odds x (t+s)*roof x := eq ▸
      Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (show s≤t+s by omega)) _
    obtain ⟨q,g⟩ := d
    unfold s roof at g
    rw [Nat.pow_succ 2 (x.log2+1),Nat.mul_comm (3^_),Nat.mul_assoc] at g
    have b := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) g
    have := odd_pow (odds x (t+s))
    rw [b] at this; omega
  have w := Nat.lt_of_le_of_ne v ne
  rw [odds_add,Nat.pow_add 3,Nat.mul_comm (3^odds x t),Nat.mul_assoc (3^_),
    run_add,Nat.pow_add,Nat.mul_assoc (2^t)] at w
  have b := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (shifted_lower _ _)) w
  rw [Nat.mul_left_comm] at b
  exact Nat.lt_of_mul_lt_mul_left b

theorem Full.margin (p : 0<x) (f : Full x) (i t : Nat) :
    2^t*(run (run x i) t+1) < 3^odds (run x i) t*roof (run x i) :=
  ((full_iff p).mp f i).strict ((f.escape p).tail i) t

end Collatz.Observation
