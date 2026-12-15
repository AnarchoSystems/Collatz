import Collatz.Frequency

/-! Fixed-point bounds on 2^p / 3^q, including exponents too large to expand. -/
namespace Collatz.PowerBracket

structure Box where
  lo : Nat
  hi : Nat

def Valid (D p q : Nat) (b : Box) : Prop :=
  b.lo * 3^q ≤ D * 2^p ∧ D * 2^p ≤ b.hi * 3^q

def advance (D i j : Nat) (b : Box) : Box :=
  ⟨b.lo^2 * 2^i / (D * 3^j), b.hi^2 * 2^i / (D * 3^j) + 1⟩

theorem advance_valid {D p q : Nat} {b : Box} (hd : 0 < D) (v : Valid D p q b)
    (i j : Nat) : Valid D (p*2+i) (q*2+j) (advance D i j b) := by
  have pos := Nat.mul_pos hd (Nat.pow_pos (by decide : 0 < 3) (n := j))
  have l : (advance D i j b).lo * (D*3^j) ≤ b.lo^2 * 2^i := Nat.div_mul_le_self ..
  have h : b.hi^2 * 2^i ≤ (advance D i j b).hi * (D*3^j) := by
    exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _))
  have a := Nat.mul_le_mul_right (2^i) (Nat.pow_le_pow_left v.1 2)
  have c := Nat.mul_le_mul_right (2^i) (Nat.pow_le_pow_left v.2 2)
  rw [Nat.mul_pow, Nat.mul_pow] at a c
  unfold Valid
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
  have u := Nat.mul_le_mul_right ((3^q)^2) l
  have w := Nat.mul_le_mul_right ((3^q)^2) h
  rw [Nat.pow_two D] at a c
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at a c u w
  constructor
  · refine Nat.le_of_mul_le_mul_left ?_ hd
    simp only [Nat.mul_assoc, Nat.mul_comm]
    exact Nat.le_trans u a
  · refine Nat.le_of_mul_le_mul_left ?_ hd
    simp only [Nat.mul_assoc, Nat.mul_comm]
    exact Nat.le_trans c w

def enclosure (D : Nat) : Nat → Nat → Nat → Box
  | 0, _, _ => ⟨D,D⟩
  | s+1, p, q => advance D (p%2) (q%2) (enclosure D s (p/2) (q/2))

theorem valid {D : Nat} (hd : 0 < D) (s p q : Nat) (hp : p < 2^s) (hq : q < 2^s) :
    Valid D p q (enclosure D s p q) := by
  induction s generalizing p q with
  | zero =>
    simp only [Nat.pow_zero] at hp hq
    simp [Valid,enclosure,show p=0 by omega,show q=0 by omega]
  | succ s ih =>
    rw [Nat.pow_succ] at hp hq
    have h := advance_valid hd (ih (p/2) (q/2) (by omega) (by omega)) (p%2) (q%2)
    rwa [show p/2*2+p%2=p by omega, show q/2*2+q%2=q by omega] at h

def Test (D s p q B T : Nat) : Prop :=
  (B+1)*D < B*(enclosure D s p q).lo ∧
  (2*T)*(enclosure D s p q).hi ≤ (2*T+1)*D

theorem certificate {D s p q B T : Nat} (hd : 0 < D) (hp : p < 2^s) (hq : q < 2^s)
    (test : Test D s p q B T) :
    (B+1)*3^q < B*2^p ∧ (2*T)*2^p ≤ (2*T+1)*3^q := by
  obtain ⟨l,u⟩ := valid hd s p q hp hq
  have a := Nat.mul_lt_mul_of_pos_right test.1 (Nat.pow_pos (by decide : 0 < 3) (n := q))
  have b := Nat.mul_le_mul_right (3^q) test.2
  have c := Nat.mul_le_mul_left B l
  have d := Nat.mul_le_mul_left (2*T) u
  rw [Nat.mul_assoc, Nat.mul_assoc] at a
  rw [Nat.mul_assoc (2*T), Nat.mul_assoc (2*T+1)] at b
  constructor
  · have h := Nat.lt_of_lt_of_le a c
    rw [Nat.mul_left_comm, Nat.mul_left_comm B D] at h
    exact Nat.lt_of_mul_lt_mul_left h
  · have h := Nat.le_trans d b
    rw [Nat.mul_left_comm (2*T) D, Nat.mul_left_comm (2*T+1) D] at h
    exact Nat.le_of_mul_le_mul_left h hd

theorem large_test :
    Test (2^192) 58 206745572560704147 130441933147714940 (2^60) (2^55) := by
  unfold Test
  decide +kernel

open Collatz.Range Collatz.Windows

/-- A certified lower rational approximation caps the floor of a finite lap. -/
theorem ceiling {x t m p q B T : Nat} (px : 0 < x)
    (floor : ∀ i, m ≤ run x i) (pt : 0 < t) (ret : run x t = x)
    (pp : 0 < p) (pb : 0 < B) (small : t ≤ T)
    (bracket : (B+1)*3^q < B*2^p ∧ (2*T)*2^p ≤ (2*T+1)*3^q) :
    3*m < T*(2*B*p+1) := by
  have v := cycle_ratio _ _ px pt ret
  have h : Close (2*1*t) (3^q) (2^p) := by
    unfold Close
    have l : 3^q ≤ 2^p := by
      have := bracket.1
      rw [Nat.add_mul, Nat.one_mul] at this
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_right ..) this))
    have tmp {A C : Nat} (l : C ≤ A) (k : 2*T*A ≤ (2*T+1)*C) :
        2*1*t*A ≤ (2*1*t+1)*C := by
      have g := Nat.mul_le_mul_right (A-C) (show 2*1*t ≤ 2*T by omega)
      rw [Nat.mul_sub,Nat.mul_sub] at g
      rw [Nat.add_mul,Nat.one_mul] at k ⊢
      have := Nat.mul_le_mul_left (2*1*t) l
      omega
    exact tmp l bracket.2
  have bad := rational_gap pp pb bracket.1 h pt v
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt v)
  have z := Factors.deficit px ret floor e.symm
  have w : 2^t < (2*B*p+1)*d := by
    unfold Close at bad
    rw [e,Nat.mul_add,Nat.add_mul,Nat.one_mul] at bad
    rw [e,Nat.add_mul, Nat.one_mul]
    omega
  have u := Nat.mul_lt_mul_of_pos_left w pt
  rw [← Nat.mul_assoc] at u
  exact Nat.lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt z u))
    (Nat.mul_le_mul_right _ small)

theorem medium_test : Test (2^64) 15 24727 15601 55000 4000 := by
  unfold Test
  decide +kernel

end Collatz.PowerBracket
