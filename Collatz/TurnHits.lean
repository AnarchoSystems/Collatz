import Collatz.SmallHits
import Collatz.Waves

/-! Count small factors on the observation that changes at the current branch. -/
namespace Collatz.TurnHits

def target (x : Nat) := if x%2 = 0 then x+1 else x

def hit (x : Nat) : Nat :=
  if 5 ∣ target x ∨ 7 ∣ target x ∨ 11 ∣ target x then 1 else 0

def carry (x : Nat) : Nat := if x%2 = 1 ∧ 77 ∣ x+1 then 1 else 0

def table : Nat :=
  248872944512986572087323195998583604307612385844756894644544361477336158449707108552160751996302404095687246247299752728247695677978220632974910902068672075837670109989995596618948959953213049797666723501072381830039597977506072573631529816626983782797914827419835774963747366041433983497005595527150256203332376677957508904846580479161328866825920222642204382578839425950177667726314548906244080101436755263859816

def score (x : Nat) := table / 12^(x%385) % 12

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem check : ∀ i : Fin 770,
    2*(i.val%2) + score (step i.val) ≤ 1 + 10*hit i.val + carry i.val + score i.val := by
  decide +kernel

theorem edge (x : Nat) :
    2*(x%2) + score (step x) ≤ 1 + 10*hit x + carry x + score x := by
  have h := check ⟨x%770, Nat.mod_lt _ (by decide)⟩
  have r : step (x%770) % 385 = step x % 385 := by
    unfold step
    split <;> split <;> omega
  have u : hit (x%770) = hit x := by
    unfold hit target
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 770)]
    split <;> split <;> split <;> omega
  have v : carry (x%770) = carry x := by
    unfold carry
    split <;> split <;> omega
  unfold score at *
  dsimp only at h
  rw [r, u, v, Nat.mod_mod_of_dvd _ (by decide : 385 ∣ 770),
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 770)] at h
  exact h

def count (x : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => count x t + hit (run x t)

/-- Length of the terminal string of odd inputs with 77 dividing y+1. -/
def streak (x : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => if carry (run x t) = 1 then streak x t + 1 else 0

theorem power (x t : Nat) (h : 0 < streak x t) :
    77 * 3^(streak x t) ∣ run x t + 1 := by
  induction t with
  | zero => simp [streak] at h
  | succ t ih =>
    rw [streak] at h ⊢
    split at h
    · rename_i e
      rw [ite_eq_left e, run_add]
      unfold carry at e
      split at e
      · rename_i u
        have prev : 77*3^streak x t ∣ run x t + 1 := by
          by_cases z : streak x t = 0
          · simpa [z] using u.2
          exact ih (by omega)
        have eq : 3*(run x t+1) = 2*(run (run x t) 1+1) := by
          change _ = 2*(step (run x t)+1)
          unfold step
          split <;> omega
        have v := Nat.mul_dvd_mul_left 3 prev
        rw [eq, Nat.mul_left_comm, ← Nat.pow_succ'] at v
        exact ((by decide : Nat.Coprime 77 2).mul_left
          ((by decide : Nat.Coprime 3 2).pow_left _)).dvd_of_dvd_mul_left v
      contradiction
    omega

theorem ends {x t : Nat} (h : 0 < streak x t) (e : carry (run x t) ≠ 1) :
    hit (run x t) = 1 := by
  have v := Nat.dvd_trans (Nat.dvd_mul_right ..) (power x t h)
  have w := Nat.dvd_trans (by decide : 7 ∣ 77) v
  unfold carry at e
  unfold hit target
  split at e
  · contradiction
  rw [ite_eq_left (by omega : run x t % 2 = 0)]
  exact ite_eq_left (Or.inr (Or.inl w))

def paid (x : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => paid x t + if carry (run x t) = 1 then 0 else hit (run x t)*streak x t

theorem budget (x t : Nat) :
    2*odds x t + score (run x t) ≤
      t + 10*count x t + paid x t + streak x t + score x := by
  induction t with
  | zero => simp [run, odds, count, paid, streak]
  | succ t ih =>
    have u := edge (run x t)
    rw [odds_add, run_add, count, paid, streak]
    simp only [odds, Nat.add_zero, run]
    split
    · omega
    · rename_i e
      have z : carry (run x t) = 0 := by unfold carry at e ⊢; split <;> simp_all
      by_cases h : 0 < streak x t
      · have := ends h e
        rw [ends h e, Nat.one_mul]
        omega
      omega

theorem cap {x t H : Nat} (bound : ∀ i < t, run x i + 1 < 77*3^(H+1)) :
    paid x t ≤ H*count x t := by
  induction t with
  | zero => simp [paid,count]
  | succ t ih =>
    have l : streak x t ≤ H := by
      apply Nat.le_of_not_gt
      intro bad
      have v := Nat.le_of_dvd (Nat.succ_pos _) (power x t (by omega))
      exact Nat.not_lt_of_ge (Nat.le_trans
        (Nat.mul_le_mul_left 77 (Nat.pow_le_pow_right (by decide) bad)) v) (bound t (by omega))
    rw [paid,count,Nat.mul_add,Nat.mul_comm (hit _)]
    apply Nat.add_le_add (ih (fun i hi => bound i (by omega)))
    split
    · exact Nat.zero_le _
    exact Nat.mul_le_mul_right _ l

private theorem lap {x t H : Nat} (hx : 32 ≤ x)
    (floor : ∀ i < t, 32 ≤ run x i) (ret : run x t = x)
    (bound : ∀ i < t, run x i + 1 < 77*3^(H+1)) :
    t ≤ 4*(10+H)*count x t + 4*H := by
  have b := budget x t
  rw [ret] at b
  have v := SmallHits.rate floor (by omega) (by omega)
  have c := cap bound
  have s : streak x t ≤ H := by
    cases t with
    | zero => simp [streak]
    | succ t =>
      apply Nat.le_of_not_gt
      intro bad
      have l := Nat.le_of_dvd (Nat.succ_pos _) (power x (t+1) (by omega))
      rw [ret] at l
      have u : x+1 < 77*3^(H+1) := bound 0 (by omega)
      exact Nat.not_lt_of_ge (Nat.le_trans
        (Nat.mul_le_mul_left 77 (Nat.pow_le_pow_right (by decide) bad)) l) u
  rw [Nat.mul_assoc, Nat.add_mul]
  omega

theorem count_add (x a b : Nat) :
    count x (a+b) = count x a + count (run x a) b := by
  induction b with
  | zero => simp [count]
  | succ b ih =>
    rw [← Nat.add_assoc, count, ih, run_add, count, Nat.add_assoc]

theorem cycle {x t H : Nat} (hx : 32 ≤ x) (ret : run x t = x)
    (floor : ∀ i < t, 32 ≤ run x i)
    (bound : ∀ i < t, run x i + 1 < 77*3^(H+1)) :
    t ≤ 4*(10+H)*count x t := by
  have iter (j : Nat) :
      count x (t*j) = count x t * j ∧
      ∀ i < t*j, 32 ≤ run x i ∧ run x i + 1 < 77*3^(H+1) := by
    induction j with
    | zero => simp [count]
    | succ j ih =>
      rw [Nat.mul_succ, count_add, ih.1, run_cycle _ _ _ ret, Nat.mul_succ]
      refine ⟨rfl, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i (t*j) with l|l
      · exact ih.2 i l
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [run_add, run_cycle _ _ _ ret]
      exact ⟨floor k (by omega),bound k (by omega)⟩
  let j := 4*H+1
  have h := lap (H := H) hx (fun i hi => ((iter j).2 i hi).1)
    (run_cycle x t j ret) (fun i hi => ((iter j).2 i hi).2)
  rw [(iter j).1, ← Nat.mul_assoc] at h
  apply Nat.le_of_not_gt
  intro l
  have v := Nat.mul_le_mul_right j l
  rw [Nat.succ_mul] at v
  omega

theorem escape {x : Nat} (esc : Escapes x) (N : Nat) :
    ∃ i ≥ N, hit (run x i) = 1 := by
  let y := run x N
  have tail : Escapes y := esc.tail N
  obtain ⟨a,h⟩ := multiplier_diverges y tail 1
  obtain ⟨i,l,ev,_⟩ := Waves.cofinal tail (a+100)
  have w : 2^(i+1) < 3^odds y (i+1) := by simpa using h (i+1) (by omega)
  have gap : i+1+11 < 2*odds y (i+1) := by
    apply Nat.lt_of_not_ge
    intro low
    have v := Nat.pow_lt_pow_left w (by decide : 2 ≠ 0)
    rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (odds _ _)] at v
    have u := Nat.le_trans (Nat.le_of_lt v) (Nat.pow_le_pow_right (by decide : 0 < 3) low)
    have z : 3^(i+1+11) < 2^((i+1)*2) := by
      obtain ⟨r,er⟩ := Nat.exists_eq_add_of_le (by omega : 100 ≤ i+1)
      rw [er, Nat.add_right_comm, Nat.add_mul, Nat.pow_add, Nat.pow_add 2, Nat.mul_comm r,
        Nat.pow_mul 2 2]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide)))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) r))
    omega
  apply Classical.byContradiction
  intro no
  have zero (t : Nat) : count y t = 0 ∧ paid y t = 0 := by
    induction t with
    | zero => simp [count,paid]
    | succ t ih =>
      have u : hit (run y t) ≠ 1 := fun e => no ⟨N+t,by omega,by rw [run_add]; exact e⟩
      have v : hit (run y t) = 0 := by
        unfold hit at u ⊢
        split at u <;> simp_all only [ite_true, ite_false] <;> contradiction
      simp [count,paid,v,ih]
  have b := budget y (i+1)
  have v : carry (run y i) = 0 := by unfold carry; split <;> omega
  rw [(zero _).1, (zero _).2, streak, v, ite_eq_right (by decide : 0 ≠ 1)] at b
  have : score y < 12 := Nat.mod_lt _ (by decide)
  omega

theorem leaves {x : Nat} (h : hit x = 1) :
    ∃ p, (p = 5 ∨ p = 7 ∨ p = 11) ∧ p ∣ target x ∧ ¬ p ∣ step x ∧ ¬ p ∣ step x+1 := by
  unfold hit at h
  split at h
  · rename_i u
    rcases u with a|a|a
    · refine ⟨5,by decide,a,?_⟩
      unfold target at a
      unfold step
      split <;> split at a <;> omega
    · refine ⟨7,by decide,a,?_⟩
      unfold target at a
      unfold step
      split <;> split at a <;> omega
    · refine ⟨11,by decide,a,?_⟩
      unfold target at a
      unfold step
      split <;> split at a <;> omega
  contradiction

end Collatz.TurnHits
