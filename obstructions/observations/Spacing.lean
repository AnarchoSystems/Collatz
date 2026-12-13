import obstructions.observations.Shadow

namespace Collatz.Observation

variable {x D t K C : Nat}

/-- All normalized values stay within a factor 1 + 1/D of x. -/
def Tight (x D : Nat) :=
  ∀ s, D*(2^s*run x s) ≤ (D+1)*(3^odds x s*x)

theorem tail_tight (esc : Escapes x) (m : x%3≠0)
    (floor : ∀ i, 2^K ≤ run x i) (hk : 900≤K)
    (d : D*101^K ≤ (D+1)*reserve K) : Tight x D := by
  intro t
  let i := pmax x t
  have p := tail_product K i hk _ (free_inputs x t esc.sep (fun a b l _ => esc a b l)) (by
    intro z hz
    obtain ⟨ho,j,hj,rfl⟩ := mem_inputs hz
    refine ⟨fun k => ?_,⟨by have := esc.high j; omega,ho,avoid_three x j m⟩,floor j,?_⟩
    · rw [← run_add]; exact esc.high _
    · have h : run x j ≤ i := pmax_ge x t j (by omega)
      exact Nat.lt_of_le_of_lt (Nat.le_trans h (Nat.le_add_left _ K)) Nat.lt_two_pow_self)
  have b := Nat.le_of_mul_le_mul_right (Nat.le_trans p (Nat.mul_le_mul_left _
    (show reserve (K+i) ≤ 101^(K+i) from Nat.sub_le ..))) (Nat.pow_pos (by decide))
  obtain ⟨_,hi,lo⟩ := inputs_spec x t
  rw [hi,lo] at b
  have px : 0<x := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (floor 0)
  have e := traj x t
  rw [Nat.mul_right_comm _ (evP x t),Nat.mul_right_comm x] at e
  have eq := Nat.eq_of_mul_eq_mul_right (evP_pos x t px) e
  let X := 2^t*run x t
  let Y := 3^odds x t*x
  have r : X^9*reserve K ≤ Y^9*101^K := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (odP_pos x t px) (n := 9))
    unfold X Y
    rw [Nat.mul_right_comm _ (reserve K),← Nat.mul_pow,eq]
    have h := Nat.mul_le_mul_left (x^9) b
    simp only [Nat.mul_pow,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h ⊢
    exact h
  have w : D*X^9 ≤ (D+1)*Y^9 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0<101) (n:=K))
    calc
      _ = X^9*(D*101^K) := by ac_rfl
      _ ≤ X^9*((D+1)*reserve K) := Nat.mul_le_mul_left _ d
      _ = (D+1)*(X^9*reserve K) := by ac_rfl
      _ ≤ _ := by rw [Nat.mul_assoc (D+1) (Y^9)]; exact Nat.mul_le_mul_left _ r
  obtain ⟨c,g,_⟩ := cycle_eq x t
  have h : Y≤X := by unfold X Y; omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos
    (show 0<Y from Nat.mul_pos (Nat.pow_pos (by decide)) px) (n:=8))
  change D*X*Y^8 ≤ (D+1)*Y*Y^8
  rw [Nat.mul_assoc,Nat.mul_assoc (D+1)]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 8)))
    (by rw [← Nat.pow_succ',← Nat.pow_succ']; exact w)

theorem Tight.ceiling (q : Tight x D) (bad : ¬Below (run x t)) :
    D*(2^t*roof (run x t)) ≤ (D+1)*(3^odds x t*x) := by
  simp only [Below,Classical.not_forall,Nat.not_le] at bad
  obtain ⟨s,h⟩ := bad
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<3) (n:=odds (run x t) s))
  calc
    _ = D*(2^t*(3^odds (run x t) s*roof (run x t))) := by ac_rfl
    _ ≤ D*(2^t*(2^s*run (run x t) s)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_lt h))
    _ = D*(2^(t+s)*run x (t+s)) := by rw [Nat.pow_add,run_add,Nat.mul_assoc (2^t)]
    _ ≤ _ := by
      have l := q (t+s)
      rw [odds_add,Nat.pow_add 3] at l
      exact Nat.le_trans l (Nat.le_of_eq (by ac_rfl))


def delta (a k : Nat) := (3^a-2^k)+(2^k-3^a)

theorem close_clocks (p : 0<x) (q : Tight x D) (b : ¬Below x)
    (c : ¬Below (run x t)) :
    D*delta (odds x t) (jump x t) ≤ 3^odds x t := by
  have eq : 2^t*roof (run x t)=2^jump x t*roof x := by
    unfold roof
    rw [← Nat.pow_add,← Nat.pow_add,← Nat.add_assoc,← Nat.add_assoc,
      ← show clock x t=t+(run x t).log2 from rfl,clock_eq p,Nat.add_comm x.log2]
  have v := q.ceiling c
  rw [eq,Nat.succ_mul] at v
  have h := q.ceiling (t:=0) (by exact b)
  simp only [run,odds,Nat.pow_zero,Nat.succ_mul,Nat.zero_mul,Nat.zero_add] at h
  have y := Nat.mul_le_mul_left (3^odds x t) h
  rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_left_comm (3^_) D x] at y
  have r : x≤roof x := Nat.le_of_lt Nat.lt_log2_self
  have u := Nat.mul_le_mul_left D (Nat.mul_le_mul_left (3^odds x t) r)
  have z : 3^odds x t*x ≤ 2^jump x t*roof x := by
    rw [← eq]
    obtain ⟨a,g,_⟩ := cycle_eq x t
    exact Nat.le_trans (by omega : 3^odds x t*x ≤ 2^t*run x t)
      (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_log2_self))
  have j := Nat.mul_le_mul_left D z
  apply Nat.le_of_mul_le_mul_right _ (show 0<roof x from Nat.two_pow_pos _)
  unfold delta
  rw [Nat.mul_assoc,Nat.add_mul,Nat.sub_mul,Nat.sub_mul,Nat.mul_add,
    Nat.mul_sub,Nat.mul_sub]
  have := Nat.mul_le_mul_left (3^odds x t) r
  omega

/-- External Diophantine input in integer form. -/
def PowerGap (C : Nat) :=
  ∀ a k, 0<a → 3^a ≤ C*a^8*delta a k

theorem spacing (p : 0<x) (q : Tight x D) (b : ¬Below x)
    (c : ¬Below (run x t)) (a : 0<odds x t) (gap : PowerGap C) :
    D ≤ C*(odds x t)^8 := by
  have g := gap _ (jump x t) a
  have d := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) g)
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans (close_clocks p q b c) g) d


set_option exponentiation.threshold 1000 in
theorem budget (k : Nat) :
    2^k*101^(900+100*k) ≤ (2^k+1)*reserve (900+100*k) := by
  let K := 900+100*k
  have g : (2^k+1)*(3636*100^K) ≤ 101^K := by
    have d : 2^k+1≤2*2^k := by have := Nat.two_pow_pos k; omega
    apply Nat.le_trans (Nat.mul_le_mul_right _ d)
    unfold K
    rw [Nat.pow_add,Nat.pow_add, Nat.pow_mul,Nat.pow_mul]
    calc
      _ = (7272*100^900)*(2*100^100)^k := by
        rw [Nat.mul_pow,show 7272=2*3636 by decide]; ac_rfl
      _ ≤ _ := Nat.mul_le_mul (by decide +kernel) (Nat.pow_le_pow_left (by decide +kernel) _)
  unfold reserve
  rw [Nat.mul_sub,Nat.add_mul,Nat.one_mul]
  change (2^k+1)*(3636*100^(900+100*k)) ≤ 101^(900+100*k) at g
  omega

theorem escape_spacing (esc : Escapes x) (m : x%3≠0) (k : Nat)
    (floor : ∀ i, 2^(900+100*k) ≤ run x i)
    (b : ¬Below x) (c : ¬Below (run x t)) (a : 0<odds x t) (gap : PowerGap C) :
    2^k ≤ C*(odds x t)^8 :=
  spacing (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (floor 0))
    (tail_tight esc m floor (by omega) (budget k)) b c a gap

theorem uniform_tight {B : Nat} (h : Centered.Bounded x B) (d : D*B≤x) :
    Tight x D := by
  intro t
  have g := Centered.balance x t
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (3^_) 2,
    Nat.mul_left_comm (2^t) 2] at g
  have l := h 0 t
  rw [run] at l
  have y : 2^t*run x t ≤ 3^odds x t*x + B*3^odds x t := by
    have j : 3^odds x t ≤ B*3^odds x t := by
      have u := h 0 0
      simp only [odds,Nat.pow_zero,Centered.back,Nat.mul_one] at u
      exact Nat.le_mul_of_pos_left _ u
    omega
  have v := Nat.mul_le_mul_left D y
  rw [Nat.mul_add,← Nat.mul_assoc D B] at v
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.le_trans v (Nat.add_le_add_left (by
    rw [Nat.mul_comm (3^_) x]; exact Nat.mul_le_mul_right _ d) _)

theorem uniform_spacing {B : Nat} (p : 0<x) (h : Centered.Bounded x B)
    (b : ¬Below x) (c : ¬Below (run x t)) (a : 0<odds x t) (gap : PowerGap C) :
    x/B ≤ C*(odds x t)^8 :=
  spacing p (uniform_tight h (Nat.div_mul_le_self x B)) b c a gap


theorem positive_delta {a : Nat} (pa : 0<a) (k : Nat) : 0<delta a k := by
  have ne : 3^a ≠ 2^k := by
    cases k with
    | zero =>
      have := Nat.pow_lt_pow_right (by decide : 1<3) pa
      simp only [Nat.pow_zero] at this ⊢
      omega
    | succ k =>
      rw [Nat.pow_succ]
      have := odd_pow a
      omega
  unfold delta
  omega

theorem sparse_crossings (p : 0<x) (e : Escapes x) (L : Nat) :
    ∃ N, ∀ i≥N, ∀ s, ¬Below (run x i) → ¬Below (run (run x i) s) →
      0<odds (run x i) s → L<odds (run x i) s := by
  let k := 2*L+1
  obtain ⟨j,u⟩ := reaches_unit x p
  obtain ⟨n,h⟩ := e.eventually (2^(900+100*k))
  refine ⟨n+j,fun i l s b c a => ?_⟩
  have m : run x i%3≠0 := by
    obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le (by omega : j≤i)
    rw [eq,run_add]; exact avoid_three _ _ u
  have q := tail_tight (e.tail i) m (fun r => by rw [← run_add]; exact h _ (by omega))
    (by omega) (budget k)
  have w := close_clocks (run_pos x i p) q b c
  have y := Nat.le_trans (Nat.le_mul_of_pos_right _ (positive_delta a _)) w
  have z : 3^L < 2^k := by
    unfold k
    rw [Nat.pow_succ,Nat.pow_mul]
    have := Nat.pow_le_pow_left (by decide : 3≤2^2) L
    have := Nat.pow_pos (by decide : 0<3) (n:=L)
    omega
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<3)).mp (Nat.lt_of_lt_of_le z y)

end Collatz.Observation
