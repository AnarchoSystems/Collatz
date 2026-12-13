import obstructions.overlap.Plane
import obstructions.overlap.Grouping

namespace Collatz.Joint
open Grouping Plane

theorem support {a b s t x y C E R k : Nat} (h : C*E ∣ R^k) :
    ∃ j, (3^(a+b)*x)*(3^b*C)*(2^s*E)*(2^t*y) ∣ (6*x*y*R)^j := by
  let j := a+b+b+s+t+k+1
  have p := Nat.pow_dvd_pow 3 (show a+b+b ≤ j by unfold j; omega)
  have f := Nat.pow_dvd_pow 2 (show s+t ≤ j by unfold j; omega)
  have u : x*y ∣ (x*y)^j := by simpa using Nat.pow_dvd_pow (x*y) (show 1 ≤ j by unfold j; omega)
  have d := Nat.dvd_trans h (Nat.pow_dvd_pow R (show k≤j by unfold j; omega))
  have g := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul p f) u) d
  rw [← Nat.mul_pow,← Nat.mul_pow,← Nat.mul_pow,Nat.pow_add 3 (a+b),Nat.pow_add 2] at g
  refine ⟨j,?_⟩
  rw [Nat.mul_assoc 6 x y]
  apply Nat.dvd_trans _ g
  exact ⟨1,by rw [Nat.mul_one]; ac_rfl⟩

theorem denominator {a s E : Nat} (x : Nat) (m : E%3 ≠ 0) :
    (3^a*x).gcd (2^s*E) ∣ x := by
  have c := (Progressions.unit3 (Progressions.pow_unit s)).symm.mul_right
    (Progressions.unit3 m).symm
  have d := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right (3^a*x) (2^s*E))
    (c.symm.pow_right a)
  exact d.dvd_of_dvd_mul_left (Nat.gcd_dvd_left ..)

theorem order {m : Nat} (odd : m%2=1) (s : Nat) : Order (↑(2^s*m : Nat)) s := by
  exact ⟨m,by omega,by simp⟩

theorem split {x s r : Nat} :
    3^(odds x s+odds (run x s) r)*x + 3^odds (run x s) r * offset x s =
      2^s*(3^odds (run x s) r * run x s) := by
  rw [Nat.mul_left_comm (2^s),identity,Nat.mul_add,Nat.pow_add,Nat.mul_comm (3^odds x s),
    Nat.mul_assoc]

theorem finish {x s r : Nat} :
    3^(odds x s+odds (run x s) r)*x + 3^odds (run x s) r * offset x s +
      2^s * offset (run x s) r = 2^(s+r)*run x (s+r) := by
  rw [split,← Nat.mul_add,← identity,Nat.pow_add,run_add,Nat.mul_assoc]

/-- A single prime cover R for the two offsets, with no penalty for
shared factors. The endpoint need not be odd. -/
theorem union_bound (plane : Vojta) (q : Nat) (pq : 0<q) :
    ∃ B N : Nat, ∀ x t e y, x%2=1 → N<t → run x t=2^e*y → y%2=1 →
    ∀ s r R k, s+r=t → 0<s → 0<r → 0<R → run x s%2=1 →
    offset x s * offset (run x s) r ∣ R^k →
    (2^t)^(q+1) ≤ B*(x*(6*x*R))^(q+1)*(3^t*(x+1)) ∨ Resonant N s (t+e) := by
  obtain ⟨B,N,f⟩ := plane q pq
  refine ⟨B,N,?_⟩
  intro x t e y ox big endpt oy s r R k add ps pr pR odd h
  subst t
  have good (z l : Nat) (o : z%2=1) (p : 0<l) :
      0<offset z l ∧ offset z l%3≠0 := by
    have a : 0<odds z l := by
      cases l with
      | zero => omega
      | succ l => rw [odds,o]; omega
    have := Grouping.unit z l
    omega
  have c := good x s ox ps
  have v := good _ r odd pr
  let a := odds x s
  let b := odds (run x s) r
  let z := run x (s+r)
  have pz : 0<z := run_pos _ _ (by omega)
  obtain ⟨j,w⟩ := support (a:=a) (b:=b) (s:=s) (t:=s+r) (x:=x) (y:=z) h
  have fin := finish (x:=x) (s:=s) (r:=r)
  unfold a b z at w
  rw [← fin] at w
  have ans := f _ _ _ x _ j (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
    (Nat.mul_pos (Nat.pow_pos (by decide)) c.1)
    (Nat.mul_pos (Nat.pow_pos (by decide)) v.1) (by omega)
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) pz) pR)
    (denominator _ v.2) w
  rw [fin,split] at ans
  rcases ans with l|u
  · left
    have m : (2^(s+r)*z)^q ≤ B*(x*(6*x*R)*z)^(q+1) := by
      rw [show x*(6*x*R)*z=x*(6*x*z*R) by ac_rfl]
      exact l
    have i := Nat.mul_le_mul_right (2^(s+r)*z) m
    rw [← Nat.pow_succ,Nat.mul_pow,Nat.mul_pow (x*(6*x*R)),← Nat.mul_assoc B,
      Nat.mul_right_comm _ (z^(q+1))] at i
    have t := Nat.le_of_mul_le_mul_right i (Nat.pow_pos pz)
    exact Nat.le_trans t (Nat.mul_le_mul_left _ (Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.le_succ _)) (Sparse.growth x _)))
  right
  rw [endpt,← Nat.mul_assoc (2^(s+r)),← Nat.pow_add] at u
  apply resonance _ _ (order oy _) (by omega) u
  · exact ⟨↑(3^(a+b)*x : Nat),by
      have m : 3^(a+b)*x%2=1 := by rw [Nat.mul_mod,odd_pow,ox]
      omega,by simp [a,b]⟩
  · exact order (by rw [Nat.mul_mod,odd_pow,odd]) _

def cuts (N t : Nat) :=
  (List.range (N+1)).flatMap fun d =>
    (List.range (N+1)).flatMap fun c =>
      (List.range (2*N+1)).map fun e => (c*t+e-N)/d

theorem cuts_length (N t : Nat) :
    (cuts N t).length=(N+1)*((N+1)*(2*N+1)) := by
  simp [cuts,List.length_flatMap,List.map_const',List.sum_replicate_nat]

def Slope (N s t : Nat) :=
  ∃ d c : Nat, 0<d ∧ d≤N ∧ c≤N ∧ d*s ≤ c*t+N ∧ c*t ≤ d*s+N

theorem slope {N s t : Nat} (h : Resonant N s t) : Slope N s t := by
  have one (i j a b : Nat) (u : i≤N) (v : b≤N) (p : a<i)
      (l : i*s+j*t ≤ a*s+b*t+N) (r : a*s+b*t ≤ i*s+j*t+N) :
      Slope N s t := by
    let d := i-a
    let c := b-j
    have e : d*s = i*s-a*s := Nat.sub_mul ..
    have f : c*t = b*t-j*t := Nat.sub_mul ..
    have m := Nat.mul_le_mul_right s (Nat.le_of_lt p)
    have size : d*s ≤ c*t+N ∧ c*t ≤ d*s+N := by omega
    exact ⟨d,c,by unfold d; omega,by unfold d; omega,by unfold c; omega,size⟩
  obtain ⟨i,j,a,b,u,v,w,z,h,l,r⟩ := h
  rcases Nat.lt_or_gt_of_ne h with p|p
  · exact one a b i j w v p r l
  exact one i j a b u z p l r

theorem cover {N s t : Nat} (h : Resonant N s t) : s ∈ cuts N t := by
  obtain ⟨d,c,p,u,v,a,b⟩ := slope h
  simp only [cuts,List.mem_flatMap,List.mem_range,List.mem_map]
  refine ⟨d,by omega,c,by omega,d*s+N-c*t,by omega,?_⟩
  rw [show c*t+(d*s+N-c*t)-N=d*s by omega]
  exact Nat.mul_div_cancel_left _ p

end Collatz.Joint
