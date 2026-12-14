import Collatz.Pump
import Collatz.Mirror

namespace Collatz.Polymaps.DyadicCost

variable {C x y h a b c p k t : Nat} {v : Nat → Nat}

/-- A signed translation is represented by c minus b. -/
def Edge (C x y : Nat) :=
  ∃ h a b c : Nat, 2^h ≤ C ∧ a+b ≤ C ∧ a+c ≤ C ∧ 2^h*y+b = a*x+c

def Path (C : Nat) (v : Nat → Nat) := ∀ i, Edge C (v i) (v (i+1))

private theorem budget {u w n : Nat} (l : a+b ≤ C) (r : u ≤ n) (s : w ≤ n) :
    a*u+w*b ≤ C*n := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right n l)
  rw [Nat.add_mul,Nat.mul_comm w]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ r) (Nat.mul_le_mul_left _ s)

theorem compose (path : Path C v) (t : Nat) :
    ∃ h a b c : Nat, 2^h ≤ C^t ∧ a ≤ C^t ∧ b ≤ C^t ∧ c ≤ C^t ∧
      2^h*v t+b = a*v 0+c := by
  induction t with
  | zero => exact ⟨0,1,0,0,by simp,by simp,by simp,by simp,rfl⟩
  | succ t ih =>
    obtain ⟨H,A,B,D,hH,hA,hB,hD,eq⟩ := ih
    obtain ⟨h,a,b,c,lh,lb,lc,e⟩ := path t
    rw [Nat.pow_succ']
    refine ⟨H+h,a*A,a*B+2^H*b,a*D+2^H*c,?_,
      Nat.mul_le_mul (by omega) hA,budget lb hB hH,budget lc hD hH,?_⟩
    · rw [Nat.pow_add,Nat.mul_comm]
      exact Nat.mul_le_mul lh hH
    have l := congrArg (fun z => 2^H*z) e
    have r := congrArg (fun z => a*z) eq
    simp only [Nat.mul_add] at l r
    rw [Nat.mul_left_comm (2^H) a] at l
    rw [Nat.pow_add,Nat.mul_assoc (2^H),Nat.mul_assoc a A]
    omega

private theorem residue_bound {L R U V m : Nat}
    (l : m ∣ L) (r : m ∣ R) (e : L+U = R+V) (ne : U ≠ V)
    (u : U ≤ C) (w : V ≤ C) : m ≤ C := by
  rcases Nat.lt_or_gt_of_ne ne with g | g
  · have d : m ∣ V-U := by
      apply (Nat.dvd_add_iff_right r).mpr
      rw [show R+(V-U) = L by omega]
      exact l
    have z := Nat.le_of_dvd (by omega : 0 < V-U) d
    omega
  have d : m ∣ U-V := by
    apply (Nat.dvd_add_iff_right l).mpr
    rw [show L+(U-V) = R by omega]
    exact r
  have z := Nat.le_of_dvd (by omega : 0 < U-V) d
  omega

theorem tagged {s r M : Nat} (path : Path C v)
    (start : v 0 = x+s) (stop : v t = y+r) (ls : s ≤ M) (lr : r ≤ M)
    (odd : Nat.Coprime p 2) (input : p^(k+1) ∣ x)
    (output : p^k ∣ y) (drop : ¬ p^(k+1) ∣ y) :
    p^k ≤ C^t*(1+M) := by
  obtain ⟨H,A,B,D,hH,hA,hB,hD,eq⟩ := compose path t
  rw [start,stop,Nat.mul_add,Nat.mul_add A] at eq
  have z : p^k ∣ x := Nat.dvd_trans
    (by rw [Nat.pow_succ]; exact Nat.dvd_mul_right _ _) input
  have e : 2^H*y+(B+2^H*r) = A*x+(D+A*s) := by omega
  have ne : B+2^H*r ≠ D+A*s := by
    intro same
    rw [same] at e
    have f := Nat.add_right_cancel e
    apply drop
    apply (odd.pow (k+1) H).dvd_of_dvd_mul_left
    rw [f]
    exact Nat.dvd_mul_left_of_dvd input _
  rw [Nat.mul_add,Nat.mul_one]
  exact residue_bound (Nat.dvd_mul_left_of_dvd output _)
    (Nat.dvd_mul_left_of_dvd z _) e ne
    (Nat.add_le_add hB (Nat.mul_le_mul hH lr)) (Nat.add_le_add hD (Nat.mul_le_mul hA ls))


theorem direct (path : Path C v) (odd : Nat.Coprime p 2)
    (input : p^(k+1) ∣ v 0) (output : p^k ∣ v t) (drop : ¬ p^(k+1) ∣ v t) :
    p^k ≤ C^t := by
  have z := tagged (M:=0) (s:=0) (r:=0) path rfl rfl
    (Nat.le_refl _) (Nat.le_refl _) odd input output drop
  simpa using z

private theorem half (l : 2 ≤ C) (even : x%2 = 0) : Edge C x (x/2) :=
  ⟨1,1,0,0,l,by omega,by omega,by omega⟩

theorem ordinary (x : Nat) : Path 4 (run x) := by
  intro i
  have z : run x (i+1) = step (run x i) := run_add x i 1
  rw [z]
  unfold step
  by_cases e : run x i % 2 = 0
  · rw [ite_eq_left e]
    exact half (by decide) e
  rw [ite_eq_right e]
  exact ⟨1,3,0,1,by decide,by decide,by decide,by omega⟩

theorem mirror (x : Nat) : Path 4 (Mirror.run x) := by
  intro i
  have z : Mirror.run x (i+1) = Mirror.step (Mirror.run x i) := Mirror.run_add x i 1
  rw [z]
  unfold Mirror.step
  by_cases e : Mirror.run x i % 2 = 0
  · rw [ite_eq_left e]
    exact half (by decide) e
  rw [ite_eq_right e]
  exact ⟨1,3,1,0,by decide,by decide,by decide,by omega⟩

theorem plus_five (x : Nat) : Path 8 (Family.runB 5 x) := by
  intro i
  rw [Pump.run_succ]
  unfold Family.stepB
  by_cases e : Family.runB 5 x i % 2 = 0
  · rw [ite_eq_left e]
    exact half (by decide) e
  rw [ite_eq_right e]
  exact ⟨1,3,0,5,by decide,by decide,by decide,by omega⟩

theorem controls :
    run 75 2 = 170 ∧ Mirror.run 25 2 = 55 ∧ Family.runB 5 25 1 = 40 ∧
    25 ∣ 75 ∧ 5 ∣ 170 ∧ ¬ 25 ∣ 170 ∧ 5 ∣ 55 ∧ ¬ 25 ∣ 55 ∧ 5 ∣ 40 ∧ ¬ 25 ∣ 40 := by
  decide

end Collatz.Polymaps.DyadicCost
