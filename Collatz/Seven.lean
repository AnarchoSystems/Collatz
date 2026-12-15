import Std

namespace Collatz.Seven

/-- Two odd paths to a common endpoint. The original divisors are 2 or 4.
Both paths use powers of two.
The suffix potential has common denominator v and current numerator u.
The first two indices after v are the products of the divisors. -/
inductive Pair (v : Nat) : Nat → Nat → Nat → Nat → Nat → Prop
  | done (x : Nat) : Pair v 1 1 x x v
  | back {A B x z X Z u U L K : Nat}
      (a : A = 2 ∨ A = 4) (b : ∃ k, B = 2^(k+1))
      (ox : x % 2 = 1) (oz : z % 2 = 1)
      (ex : 3*x+1 = A*X) (ez : 3*z+1 = B*Z)
      (recurrence : 3*u = v + A*U) (cap : u < 7*v)
      (tail : Pair v L K X Z U) : Pair v (A*L) (B*K) x z u

private theorem splitPow {B : Nat} (b : ∃ k, B = 2^(k+1)) :
    B = 2 ∨ ∃ k, B = 4*k ∧ 0 < k := by
  obtain ⟨k,rfl⟩ := b
  cases k with
  | zero => exact Or.inl rfl
  | succ k =>
    right
    refine ⟨2^k, ?_, Nat.pow_pos (by decide)⟩
    rw [Nat.pow_succ',Nat.pow_succ',← Nat.mul_assoc]

private theorem scale {A B p c X Z z : Nat}
    (a : A = 2 ∨ A = 4) (b : ∃ k, B = 2^(k+1))
    (hp : p = 1 ∨ p % 2 = 0) (small : p = 1 → c ≤ 2)
    (par : p = 1 → c % 2 = 0) (hx : A*X % 3 = 1)
    (hz : 3*z+1 = B*Z) (eq : Z = p*X+c) :
    ∃ q, B*p = A*q := by
  rcases splitPow b with rfl | ⟨k,rfl,_⟩
  · rcases a with rfl | rfl
    · exact ⟨p,rfl⟩
    rcases hp with rfl | h
    · simp only [Nat.one_mul] at eq
      specialize small rfl
      specialize par rfl
      omega
    · exact ⟨p/2, by omega⟩
  · rw [Nat.mul_assoc]
    rcases a with rfl | rfl
    · exact ⟨2*(k*p),by omega⟩
    · exact ⟨k*p,rfl⟩

theorem compare {v L K x z u : Nat} (h : Pair v L K x z u) :
    ∃ p c, K = p*L ∧ z = p*x+c ∧ (∃ i, p = 2^i) ∧ (p = 1 ∨ p%2 = 0) ∧
      (p = 1 → c%2 = 0) ∧ (p%2 = 0 → c%2 = 1) ∧
      (p = 1 → c = 0) ∧ (p = 2 → c ≠ 3) ∧ (c+1)*v ≤ p*u := by
  induction h with
  | done x => exact ⟨1,0,rfl,by simp,⟨0,rfl⟩,by simp⟩
  | @back A B x z X Z u U L K a b ox oz ex ez recu cap tail ih =>
    obtain ⟨p,c,hk,eq,powp,pe,pc,ec,sm,loop,bd⟩ := ih
    obtain ⟨q,hq⟩ := scale a b pe (by intro h; rw [sm h]; decide) pc (by rw [← ex]; omega) ez eq
    have hp : 0 < p := by obtain ⟨i,rfl⟩ := powp; exact Nat.pow_pos (by decide)
    have hb : 2 ≤ B := by rcases splitPow b with h | ⟨k,h,hk'⟩ <;> omega
    have qp : 0 < q := by
      have := Nat.mul_pos (show 0 < B by omega) hp
      rw [hq] at this
      exact Nat.pos_of_mul_pos_left this
    have ident : 3*z+1 = 3*(q*x)+q+B*c := by
      rw [ez,eq,Nat.mul_add,← Nat.mul_assoc,hq,Nat.mul_right_comm A q,
        ← ex,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm x q]
    let d := z - q*x
    have zd : z = q*x+d := by unfold d; omega
    have cd : 3*d+1 = q+B*c := by omega
    have powq : ∃ i, q = 2^i := by
      obtain ⟨i,rfl⟩ := powp
      obtain ⟨k,rfl⟩ := b
      rw [← Nat.pow_add, Nat.add_right_comm, Nat.pow_succ'] at hq
      rcases a with rfl | rfl
      · exact ⟨k+i,by omega⟩
      cases h : k+i with
      | zero => rw [h,Nat.pow_zero] at hq; omega
      | succ j => rw [h,Nat.pow_succ'] at hq; exact ⟨j,by omega⟩
    have qe : q = 1 ∨ q%2 = 0 := by
      obtain ⟨i,rfl⟩ := powq
      cases i with
      | zero => exact Or.inl rfl
      | succ j => rw [Nat.pow_succ']; omega
    have odd : q%2 = 0 → d%2 = 1 := by
      intro hq'
      rw [zd,Nat.add_mod,Nat.mul_mod,hq'] at oz
      simp at oz
      exact oz
    have even : q = 1 → d%2 = 0 := by
      intro h
      rw [h,Nat.one_mul] at zd
      omega
    have bound : (d+1)*v ≤ q*u := by
      have aux := Nat.mul_le_mul_left B bd
      rw [← Nat.mul_assoc,← Nat.mul_assoc B p,hq,Nat.mul_comm A q,
        Nat.mul_assoc q] at aux
      have e : 3*((d+1)*v) ≤ 3*(q*u) := by
        rw [← Nat.mul_assoc, Nat.mul_left_comm 3 q, recu, Nat.mul_add q]
        rw [Nat.mul_add B, Nat.mul_one] at aux
        have l : 3*(d+1) ≤ q+(B*c+B) := by omega
        exact Nat.le_trans (Nat.mul_le_mul_right v l)
          (by rw [Nat.add_mul]; exact Nat.add_le_add_left aux _)
      omega
    have ds : q = 1 → d ≤ 2 := by
      intro h
      specialize even h
      rw [h,Nat.one_mul] at bound
      have : d+1 < 7 := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt bound cap)
      rw [h,Nat.mul_one] at hq
      rw [h] at cd
      rcases splitPow b with rfl | ⟨k,rfl,hk'⟩
      · omega
      · rw [Nat.mul_assoc] at hq
        have : k = 1 := by have := Nat.mul_le_mul_left k hp; omega
        subst k
        simp only [Nat.mul_one] at cd hq
        omega
    have zero : q = 1 → d = 0 := by
      intro h
      specialize ds h
      specialize even h
      rw [h,Nat.mul_one] at hq
      rw [h] at cd
      rcases splitPow b with rfl | ⟨k,rfl,hk'⟩
      · omega
      · rw [Nat.mul_assoc] at hq cd
        omega
    have avoid : q = 2 → d ≠ 3 := by
      intro h e
      rw [h] at hq cd
      rw [e] at cd
      rcases splitPow b with rfl | ⟨k,rfl,hk'⟩
      · omega
      · rw [Nat.mul_assoc] at hq cd
        have hkp := Nat.mul_le_mul_right p hk'
        have hkc := Nat.mul_le_mul_right c hk'
        have hk1 := Nat.mul_le_mul_left k hp
        by_cases h1 : k = 1
        · subst k
          simp only [Nat.one_mul] at hq cd
          omega
        have h2 : k = 2 := by omega
        subst k
        omega
    refine ⟨q,d,?_,zd,powq,qe,even,odd,zero,avoid,bound⟩
    rw [hk,← Nat.mul_assoc,hq,Nat.mul_right_comm A q,Nat.mul_comm (A*L) q]

theorem minimum {v L K x z u : Nat} (h : Pair v L K x z u) :
    L ≤ K ∧ x ≤ z ∧ (z = x ∨ 2*x+1 ≤ z) := by
  obtain ⟨p,c,hk,eq,powp,pe,pc,ec,sm,_⟩ := compare h
  have hp : 0 < p := by
    obtain ⟨j,rfl⟩ := powp
    exact Nat.pow_pos (by decide)
  have l := Nat.le_mul_of_pos_left L hp
  rcases pe with he | he
  · specialize sm he
    specialize pc he
    rw [he,Nat.one_mul] at eq
    omega
  · specialize ec he
    have := Nat.mul_le_mul_right x (show 2 ≤ p by omega)
    omega


/-- Validate exact odd divisors and strict expansion at every prefix. -/
private def trace (x P Q : Nat) : List Nat → Nat
  | [] => x
  | i::s =>
    let y := (3*x+1)/2^i
    if 0 < i ∧ 2^i*y = 3*x+1 ∧ y%2 = 1 ∧ 3*P > Q*2^i then
      trace y (3*P) (Q*2^i) s
    else 0

/-- Suffix potential numerator, denominator and maximum-cap test. -/
private def bound : List Nat → Nat × Nat × Bool
  | [] => (1,1,true)
  | i::s =>
    let (u,v,ok) := bound s
    let w := v+2^i*u
    (w,3*v,ok && decide (1000*w < 7001*(3*v)) && decide (i = 1 ∨ i = 2))

private def first : List Nat :=
  [1,2,1,2,1,2,1,2,1,2,1,2,1,2,1,2,2,1,2,2,2,1,1,2,1,1,1,1,1,1,2,1,2,1,1,2,2,1,1,1,2,1,1,1,2,2,1,1,2,1,1,1,1,1,1,1,1,1,1,2,1,2,1,1,2,1,2,1,1]
private def second : List Nat :=
  [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,1,1,1,1,1,2,1,1,3,2,1,1,1,1,2,3,1,1,1,1,1,1,3,1,1,1,2,1,1,1,1,2,2,1,2,1,1,2,1,1,2,1,4,2,5]

theorem witness :
    first.length = 69 ∧ second.length = 69 ∧
    first.sum = 94 ∧ second.sum = 93 ∧
    (bound first).2.2 = true ∧
    trace 3096721702275849946646183931 1 1 first = 130451525156234396606244432893459 ∧
    trace 1548360851137924973323091967 1 1 second = 130451525156234396606244432893459 := by
  decide +kernel

end Collatz.Seven
