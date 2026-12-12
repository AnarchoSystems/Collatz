import Collatz.Growth

namespace Collatz.Windows

theorem crossing (x y n m : Nat) (hx : 0 < x) (lt : x < y)
    (start : m ≤ n) (top : n ≤ 2*m) :
    ∃ i ≤ x, x^i*n ≤ y^i*m ∧ y^i*m*x ≤ x^i*n*y := by
  have far : x^x*n ≤ y^x*m := by
    have a := amplify x y x lt
    rw [← Nat.two_mul,Nat.mul_right_comm, Nat.mul_comm _ x] at a
    have d : 2*x^x ≤ y^x := Nat.le_of_mul_le_mul_left a hx
    apply Nat.le_trans (Nat.mul_le_mul_left _ top)
    rw [← Nat.mul_assoc,Nat.mul_comm _ 2]
    exact Nat.mul_le_mul_right _ d
  suffices ∀ b, x^b*n ≤ y^b*m →
      ∃ i ≤ b, x^i*n ≤ y^i*m ∧ y^i*m*x ≤ x^i*n*y from this x far
  intro b
  induction b with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul]
    intro l
    refine ⟨0,by omega,by simpa using l,?_⟩
    simpa using Nat.mul_le_mul start (Nat.le_of_lt lt)
  | succ b ih =>
    intro h
    by_cases t : x^b*n ≤ y^b*m
    · obtain ⟨i,l,a,c⟩ := ih t
      exact ⟨i,by omega,a,c⟩
    refine ⟨b+1,Nat.le_refl _,h,?_⟩
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm (y^b) y m,
        Nat.mul_right_comm (x^b) x n,Nat.mul_right_comm _ y x]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))

def Close (b x y : Nat) := b*y ≤ (b+1)*x

theorem close_bins {a b c d B : Nat} (hd : 0 < d)
    (l : b ≤ a) (e : B*a/b = B*c/d) : Close B (a*d) (c*b) := by
  have t := Nat.lt_mul_div_succ (B*c) hd
  rw [← e,Nat.mul_succ] at t
  have g := Nat.mul_div_le (B*a) b
  have r := Nat.mul_le_mul_left b (Nat.le_of_lt t)
  rw [Nat.left_distrib,Nat.mul_left_comm b d] at r
  have s := Nat.add_le_add (Nat.mul_le_mul_left d g) (Nat.mul_le_mul_right d l)
  unfold Close
  rw [Nat.succ_mul]
  have z := Nat.le_trans r s
  simp only [Nat.mul_comm,Nat.mul_left_comm] at z ⊢
  exact z

theorem distinct (i j : Nat) (hj : 0 < j) : 2^i ≠ 3^j := by
  cases i with
  | zero =>
    have : 1 < 3^j := Nat.pow_lt_pow_right (by decide : 1 < 3) hj
    omega
  | succ i =>
    have := odd_pow j
    rw [Nat.pow_succ]
    omega

theorem shrink {B x y t : Nat} (h : Close B (t*x) (t*y)) (ht : 0 < t) :
    Close B x y := by
  unfold Close at *
  rw [Nat.mul_left_comm B,Nat.mul_left_comm (B+1)] at h
  exact Nat.le_of_mul_le_mul_left h ht

theorem near_powers (B : Nat) :
    ∃ e j, 3^j < 2^e ∧ Close B (3^j) (2^e) ∨
           2^e < 3^j ∧ Close B (2^e) (3^j) := by
  let f := fun i : Nat => (3^i).log2
  have pos (i : Nat) : 0 < 3^i := Nat.pow_pos (by decide)
  have low (i : Nat) : 2^(f i) ≤ 3^i := Nat.log2_self_le (Nat.ne_of_gt (pos i))
  have bound (i : Nat) : B*3^i/2^(f i) ≤ B*2 := by
    have l : 3^i < 2^(f i+1) := Nat.lt_log2_self
    rw [Nat.pow_succ,Nat.mul_comm] at l
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)),Nat.succ_mul,Nat.mul_assoc]
    have := Nat.mul_le_mul_left B (Nat.le_of_lt l)
    have : 0 < 2^(f i) := Nat.pow_pos (by decide)
    omega
  obtain ⟨i,k,lt,_,same⟩ := pigeon (B*2) (fun i => B*3^i/2^(f i)) (fun i _ => bound i)
  have mono : f i ≤ f k := (Nat.le_log2 (Nat.ne_of_gt (pos k))).mpr
    (Nat.le_trans (low i) (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le mono
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  have c := close_bins (Nat.pow_pos (by decide)) (low i) same
  have d := close_bins (Nat.pow_pos (by decide)) (low k) (Eq.symm same)
  have a : 3^i*2^(f k) = (3^i*2^(f i))*2^e := by rw [he,Nat.pow_add,Nat.mul_assoc]
  have b : 3^k*2^(f i) = (3^i*2^(f i))*3^j := by rw [hj,Nat.pow_add,Nat.mul_right_comm]
  rw [a,b] at c d
  have hp := Nat.mul_pos (pos i) (Nat.pow_pos (by decide : 0 < 2) (n:=f i))
  refine ⟨e,j,?_⟩
  rcases Nat.lt_or_gt_of_ne (distinct e j (by omega)) with l | l
  · exact .inr ⟨l,shrink c hp⟩
  · exact .inl ⟨l,shrink d hp⟩

-- If the close pair points in the wrong direction, multiply its
-- reciprocal by two and take enough small steps to approach one.
theorem ratio (B : Nat) : ∃ e j, 3^j < 2^e ∧ Close B (3^j) (2^e) := by
  obtain ⟨e,j,h|⟨lt,c⟩⟩ := near_powers B
  · exact ⟨e,j,h⟩
  have hp : 0 < 2^e := Nat.pow_pos (by decide)
  obtain ⟨i,_,l,r⟩ := crossing _ _ 2 1 hp lt (by decide) (by decide)
  cases i with
  | zero => simp at l
  | succ i =>
    simp only [Nat.pow_succ _ i,Nat.mul_one] at l r
    rw [Nat.mul_right_comm _ (3^j) (2^e),Nat.mul_right_comm _ (2^e) 2,
      Nat.mul_assoc,Nat.mul_assoc] at r
    have d := Nat.le_of_mul_le_mul_right r (Nat.mul_pos hp (Nat.lt_trans hp lt))
    have z : 3^(j*i) ≤ 2^(e*i+1) := by
      rw [Nat.pow_succ,Nat.pow_mul,Nat.pow_mul]; exact d
    have ne : 2^(e*i+1) ≠ 3^(j*i) := by
      have := odd_pow (j*i)
      rw [Nat.pow_succ]
      omega
    refine ⟨_,_,Nat.lt_of_le_of_ne z (Ne.symm ne),?_⟩
    rw [Nat.pow_succ,Nat.pow_mul,Nat.pow_mul]
    unfold Close at *
    rw [Nat.mul_right_comm _ (2^e) 2] at l
    apply Nat.le_of_mul_le_mul_right _ hp
    calc
      _ = B*((2^e)^i*2*2^e) := by ac_rfl
      _ ≤ B*((3^j)^i*3^j) := Nat.mul_le_mul_left _ l
      _ = (3^j)^i*(B*3^j) := by ac_rfl
      _ ≤ (3^j)^i*((B+1)*2^e) := Nat.mul_le_mul_left _ c
      _ = _ := by ac_rfl

end Collatz.Windows

namespace Collatz.NearReturn
open Windows

theorem repeat_close {A C B r : Nat} (b : 0 < B) (p : 0 < r)
    (h : Close (2*B*r) A C) : Close B (A^r) (C^r) := by
  let D := 2*B*r
  have aux (i : Nat) (u : i ≤ r) : D*C^i ≤ (D+2*i)*A^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have l : 2*i ≤ D := Nat.le_trans (Nat.mul_le_mul_left _ (by omega : i ≤ r))
        (Nat.mul_le_mul_right _ (by omega : 2 ≤ 2*B))
      apply Nat.le_of_mul_le_mul_left _ (show 0<D by unfold D; exact Nat.mul_pos (by omega) p)
      rw [Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc D (C^i),Nat.mul_left_comm D _ C]
      calc
        _ ≤ ((D+2*i)*A^i)*((D+1)*A) := Nat.mul_le_mul (ih (by omega)) h
        _ = ((D+2*i)*(D+1))*(A^i*A) := by ac_rfl
        _ ≤ (D*(D+2*(i+1)))*(A^i*A) := by
          apply Nat.mul_le_mul_right
          rw [Nat.mul_succ,Nat.mul_comm _ D,show D+2*(i+1)=D+2*i+2 by omega,
            Nat.mul_add D (D+2*i)]
          omega
        _ = _ := by ac_rfl
  have v := aux r (by omega)
  rw [show D+2*r=2*r*(B+1) by unfold D; rw [Nat.mul_succ,Nat.mul_right_comm 2 B],
    show D=2*r*B by unfold D; ac_rfl,Nat.mul_assoc (2*r),Nat.mul_assoc (2*r) (B+1)] at v
  exact Nat.le_of_mul_le_mul_left v (by omega)

end Collatz.NearReturn
