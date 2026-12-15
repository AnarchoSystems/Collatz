import Collatz.RangeTenth
import Collatz.SparseBits

/-! Frequency of excursions above 3.12 times the minimum.
The shift sums and population argument follow Range.Excursion. -/
namespace Collatz.Range.Nineteen

variable {x y m q t M : Nat}

def high (m x : Nat) := if 78*m < 25*x then 1 else 0

def spike (m x i : Nat) :=
  decide (run x i%2 = 1 ∧ 78*m < 25*step (run x i))

theorem local_recover (large : 65536 ≤ m)
    (h : ∀ i ≤ 19*q, m ≤ run x i) (g : ∀ i ≤ 19*q, m ≤ run y i) (r : Near x y)
    (e : bits m x q = bits m y q) (a : ∀ i < 19*q, spike m x i = spike m y i) :
    Factors.block x (19*q) = Factors.block y (19*q) := by
  induction q generalizing x y with
  | zero => rfl
  | succ q ih =>
    rw [bits,bits] at e
    have := mark_lt m x
    have := mark_lt m y
    have same : mark m x = mark m y := by omega
    rw [Nat.mul_succ,Nat.add_comm] at a h g ⊢
    have d : Factors.block x 19 = Factors.block y 19 := by
      apply Classical.byContradiction
      intro diff
      obtain ⟨i,l,b,z⟩ := mismatch diff
      have v := r.follow b
      have f := a i (by omega)
      simp only [spike,decide_eq_decide] at f
      have u : m ≤ step (run x i) := by have u := h (i+1) (by omega); rw [run_add] at u; exact u
      have w : m ≤ step (run y i) := by have w := g (i+1) (by omega); rw [run_add] at w; exact w
      have both : Hot m (run x i) ∧ Hot m (run y i) := by
        unfold Near at v
        unfold Hot
        rcases Nat.mod_two_eq_zero_or_one (run x i) with k|k
        · have := even k
          have := odd (show run y i%2=1 by omega)
          omega
        have := odd k
        have := even (show run y i%2=0 by omega)
        omega
      rw [local_floor_read large (fun k a => h k (by omega)) l both.1,local_floor_read large (fun k a => g k (by omega)) l both.2] at same
      exact z same
    apply join d
    apply ih (fun i l => by rw [← run_add]; exact h _ (by omega)) (fun i l => by rw [← run_add]; exact g _ (by omega))
      (r.follow d) (by omega)
    intro i hi
    simpa only [spike,run_add] using a (19+i) (by omega)

theorem recover (large : 65536 ≤ m)
    (h : ∀ i, m ≤ run x i) (g : ∀ i, m ≤ run y i) (r : Near x y)
    (e : bits m x q = bits m y q) (a : ∀ i < 19*q, spike m x i = spike m y i) :
    Factors.block x (19*q) = Factors.block y (19*q) :=
  local_recover large (fun i _ => h i) (fun i _ => g i) r e a

def cost (m x q : Nat) := SparseBits.cost (spike m x) (19*q)

noncomputable def encode (m x q : Nat) :=
  SparseBits.pack (spike m x) (bits m x q) (19*q)

theorem code_size {r : Nat} (few : cost m x q ≤ r) :
    encode m x q < 2^(q+(q+36)/37+10*r) := by
  rw [show (q+36)/37 = (19*q+702)/703 by omega]
  exact SparseBits.size (bits_lt m x q) few

def Good (m q r x : Nat) : Bool := decide (25*x≤78*m ∧ cost m x q≤r)
noncomputable def ticket (m q x : Nat) := weight m x / m + 242*encode m x q

theorem collision {r : Nat} (large : 65536≤m) (l : m≤2^(19*q+6))
    (h : ∀ i, m≤run x i) (g : ∀ i, m≤run y i)
    (u : Good m q r x) (v : Good m q r y) (e : ticket m q x=ticket m q y) : x=y := by
  simp only [Good,decide_eq_true_eq] at u v
  have p : 0<m := by omega
  have a : m≤x := h 0
  have b : m≤y := g 0
  unfold ticket at e
  have k := congrArg (·%242) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (bin_bound p a u.1),
    Nat.mod_eq_of_lt (bin_bound p b v.1)] at k
  rw [k] at e
  have z := Nat.eq_of_mul_eq_mul_left (by decide : 0<242) (Nat.add_left_cancel e)
  obtain ⟨i,j⟩ := nearby a b p k
  obtain ⟨i',j'⟩ := nearby b a p k.symm
  obtain ⟨marks,sp⟩ := SparseBits.unpack z
  have f := recover large h g ⟨i,i'⟩ marks sp
  rw [Nat.pow_add] at l
  rcases Nat.lt_trichotomy x y with s|s|s
  · have := Nat.le_of_dvd (by omega : 0<y-x) (Factors.divides (Nat.le_of_lt s) f)
    omega
  · exact s
  have := Nat.le_of_dvd (by omega : 0<x-y) (Factors.divides (Nat.le_of_lt s) f.symm)
  omega

theorem population (large : 65536≤m) (l : m≤2^(19*q+6)) (r : Nat)
    (xs : List Nat) (f : xs.Nodup) (h : ∀ x∈xs, ∀ i, m≤run x i) :
    (xs.filter (Good m q r)).length ≤ 242*2^(q+(q+36)/37+10*r) := by
  let ys := xs.filter (Good m q r)
  have d : (ys.map (ticket m q)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (f.filter _)
    intro x y a b ne e
    obtain ⟨i,u⟩ := List.mem_filter.mp a
    obtain ⟨j,v⟩ := List.mem_filter.mp b
    exact ne (collision large l (h x i) (h y j) u v e)
  have sub : ys.map (ticket m q) ⊆ List.range (242*2^(q+(q+36)/37+10*r)) := by
    intro z hz
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp hz
    obtain ⟨i,u⟩ := List.mem_filter.mp a
    simp only [Good,decide_eq_true_eq] at u
    have := bin_bound (by omega : 0<m) (show m≤x from h x i 0) u.1
    have := code_size u.2
    apply List.mem_range.mpr
    unfold ticket
    omega
  simpa only [List.length_map,List.length_range,ys] using d.length_le_of_subset sub


theorem cost_total (ret : run x t = x) (m q : Nat) :
    total (states x t) (fun y => cost m y q) ≤ 19*q*total (states x t) (high m) := by
  suffices ∀ n, total (states x t) (fun y => SparseBits.cost (spike m y) n) ≤
      n*total (states x t) (high m) from this _
  intro n
  induction n with
  | zero => simp [total,SparseBits.cost,zero_sum]
  | succ n ih =>
    have u (y : Nat) : (spike m y n).toNat ≤ high m (run y (n+1)) := by
      rw [run_add]
      change _ ≤ high m (step (run y n))
      unfold spike high
      split
      · cases decide (run y n%2 = 1 ∧ 78*m < 25*step (run y n)) <;> decide
      · simp_all
    simp only [SparseBits.cost]
    rw [add_total,Nat.succ_mul]
    apply Nat.add_le_add ih
    apply Nat.le_trans (le_total _ _ _ u)
    rw [shift_total ret]; exact Nat.le_refl _

theorem accounting (m q r : Nat) (xs : List Nat) :
    (r+1)*xs.length ≤ (r+1)*(xs.filter (Good m q r)).length +
      (r+1)*total xs (high m) + total xs (fun y => cost m y q) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    unfold total at *
    rw [List.filter_cons,List.length_cons,Nat.mul_succ]
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    split
    · rw [List.length_cons,Nat.mul_succ]; omega
    rename_i h
    simp only [Good,decide_eq_true_eq] at h
    rw [high]
    split
    · rw [Nat.mul_one]; omega
    omega

theorem excursions (large : 65536≤m) (l : m≤2^(19*q+6)) (r : Nat)
    (floor : ∀ i, m≤run x i) (ret : run x t=x) (fresh : Fresh x t) :
    (r+1)*t ≤ (r+1)*(242*2^(q+(q+36)/37+10*r)) +
      (r+1+19*q)*total (states x t) (high m) := by
  have f : (states x t).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j _ h a
    exact fresh i j a (List.mem_range.mp h)
  have p := population large l r (states x t) f (by
    intro y h i
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    rw [← run_add]; exact floor _)
  have e := accounting m q r (states x t)
  rw [show (states x t).length=t by simp [states]] at e
  apply Nat.le_trans e
  rw [Nat.add_mul (r+1) (19*q),← Nat.add_assoc]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ p) _) (cost_total ret m q)

open PowerBracket

set_option exponentiation.threshold 700 in
set_option maxRecDepth 8192 in
theorem wide_test : Test (2^640) 258
    455148510726002707108210778151497474428489856942724858029714749185214501124103
    287166737710772740112262904660146097623817576341513144381984900371878866983783
    (2^259) (2^257) := by
  unfold Test
  decide +kernel

theorem middle_test : Test (2^64) 19 301994 190537 16000000 (2^22) := by
  unfold Test
  decide +kernel

theorem low_test : Test (2^64) 15 24727 15601 55000 8192 := by
  unfold Test
  decide +kernel

private theorem visited (c : Lap x m M) (big : 2 < x)
    (pt : 0 < t) (ret : run x t = x) (small : t ≤ 2^55) :
    0 < total (states x t) (high m) := by
  have g := finite_ratio c big pt ret small
  have e : M ∈ states x t := by
    obtain ⟨i,rfl⟩ := c.high
    apply List.mem_map.mpr
    refine ⟨i%t,List.mem_range.mpr (Nat.mod_lt i pt),?_⟩
    conv => rhs; rw [← Nat.div_add_mod i t,run_add,run_cycle _ _ _ ret]
  suffices ∀ xs : List Nat, M ∈ xs → 0 < total xs (high m) from this _ e
  intro xs u
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    unfold total at *
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp u with rfl|a
    · rw [high,ite_eq_left g]; omega
    have := ih a
    omega

private theorem lap_min (c : Lap x m M) (big : 2 < x) (pt : 0 < t)
    (ret : run x t = x) : 65536 ≤ m := by
    apply Nat.le_of_not_gt
    intro low
    obtain ⟨i,v⟩ := c.low
    have h := descentOK_sound _ _ small_65536 m c.pos low
    rw [← v] at h
    obtain ⟨j,w⟩ := hits _ (rewind _ i h)
    exact Nat.not_le_of_lt big (cycle_trivial x t j pt ret w)

set_option exponentiation.threshold 900 in
theorem finite_frequency (c : Lap x m M) (big : 2 < x)
    (pt : 0 < t) (ret : run x t = x) (fresh : Fresh x t) (small : t ≤ 2^257) :
    t ≤ 2000 * total (states x t) (high m) := by
  have large := lap_min c big pt ret
  have floor (i : Nat) : m ≤ run x i := (c.bounds (x := run x i) ⟨i,rfl⟩).1
  have px : 0 < x := by omega
  by_cases a : t ≤ 2^55
  · have seen := visited c big pt ret a
    by_cases b : t ≤ 2^22
    · by_cases d : t ≤ 8192
      · have z := ceiling px floor pt ret (by decide) (by decide) d
          (certificate (by decide) (by decide) (by decide) low_test)
        have u := excursions (q:=2) large (by omega) 0 floor ret fresh
        omega
      have z := ceiling px floor pt ret (by decide) (by decide) b
        (certificate (by decide) (by decide) (by decide) middle_test)
      have u := excursions (q:=4) large (by omega) 0 floor ret fresh
      omega
    have z := ceiling px floor pt ret (by decide) (by decide) a
      (certificate (by decide) (by decide) (by decide) large_test)
    have u := excursions (q:=9) large (by omega) 0 floor ret fresh
    omega
  have z := ceiling px floor pt ret (by decide) (by decide) small
    (certificate (by decide) (by decide) (by decide) wide_test)
  have u := excursions (q:=42) large (by omega) 0 floor ret fresh
  omega

set_option exponentiation.threshold 300 in
private theorem choose_width (big : 2^257 < t) (small : m ≤ t^16) :
    ∃ q, m ≤ 2^(19*q+6) ∧ 32*(242*2^(q+(q+36)/37+10*(q/100))) ≤ t := by
  let j := t.log2
  have u : 2^j ≤ t := Nat.log2_self_le (by omega)
  have l : 257 ≤ j := (Nat.le_log2 (by omega)).mpr (by omega)
  let q := (16*j+28)/19
  refine ⟨q,?_,?_⟩
  · have v := Nat.le_trans small (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=t))) 16)
    rw [← Nat.pow_mul] at v
    exact Nat.le_trans v (Nat.pow_le_pow_right (by decide) (by unfold q j; omega))
  apply Nat.le_trans _ u
  rw [← Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (by decide : 32*242 ≤ 2^13))
  rw [← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  by_cases a : q < 300
  · have b : q/100 ≤ 2 := by omega
    unfold q at *
    omega
  unfold q at *
  omega

set_option exponentiation.threshold 300 in
theorem long_frequency (large : 65536 ≤ m) (floor : ∀ i, m ≤ run x i)
    (ret : run x t = x) (fresh : Fresh x t) (big : 2^257 < t) (ext : LogBound) :
    t ≤ 2000 * total (states x t) (high m) := by
  obtain ⟨q,l,room⟩ := choose_width big (tall_min large floor ret (by omega) ext)
  let r := q/100
  let H := total (states x t) (high m)
  have b := excursions large l r floor ret fresh
  have u := Nat.mul_le_mul_left (r+1) room
  have w := Nat.mul_le_mul_right H (show r+1+19*q ≤ 1901*(r+1) by unfold r; omega)
  rw [Nat.mul_left_comm] at u
  rw [Nat.mul_assoc] at w
  apply Nat.le_of_mul_le_mul_left _ (show 0<r+1 by omega)
  rw [Nat.mul_left_comm (r+1) 2000]
  unfold H at w
  unfold r at *
  omega

set_option exponentiation.threshold 300 in
theorem frequency (c : Lap x m M) (big : 2 < x) (pt : 0 < t)
    (ret : run x t = x) (fresh : Fresh x t) (ext : LogBound) :
    t ≤ 2000 * total (states x t) (high m) := by
  have large := lap_min c big pt ret
  by_cases small : t ≤ 2^257
  · exact finite_frequency c big pt ret fresh small
  exact long_frequency large (fun i => (c.bounds (x:=run x i) ⟨i,rfl⟩).1) ret fresh
    (by omega) ext

end Collatz.Range.Nineteen
