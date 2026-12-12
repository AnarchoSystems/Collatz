import obstructions.transport.Tilt
import obstructions.neighbors.Translate

namespace Collatz.Tilt
open Persistence

theorem prescribe (z a t : Nat) : ∃ j, odds (z+3^a*j) t = t := by
  induction t generalizing z a with
  | zero => exact ⟨0,rfl⟩
  | succ t ih =>
    obtain ⟨u,h⟩ := Translate.pick z a 1 (by decide)
    let w := z+3^a*u
    have p : w%2=1 := by unfold w; omega
    obtain ⟨v,e⟩ := ih (step w) (a+1)
    refine ⟨u+2*v,?_⟩
    rw [Nat.mul_add,← Nat.add_assoc,Nat.mul_left_comm (3^a) 2 v]
    change odds (w+2*(3^a*v)) (t+1) = t+1
    have g : step (w+2*(3^a*v))=step w+3^(a+1)*v := by
      rw [Nat.pow_succ,Nat.mul_right_comm]
      unfold step
      split <;> split <;> omega
    rw [odds,g,e]
    omega

theorem hot_start {x b t : Nat} (l : 4*b ≤ t) (u : odds (run x b) (t+t)=t+t) :
    flag t x=1 := by
  have v := odds_add x b (t+t)
  rw [u,Nat.add_comm b,odds_add x (t+t) b,odds_add x t t] at v
  have := odds_le (run x (t+t)) b
  have := odds_le x t
  have := odds_le (run x t) t
  have a : t≤excess t x := by unfold excess; omega
  have c : t≤excess t (run x t) := by unfold excess; omega
  have z : t^2≤overlap (t*2) x := by
    simp only [overlap,Nat.mul_div_cancel _ (by decide : 0<2),score]
    exact Nat.le_min.mpr ⟨Nat.pow_le_pow_left a _,Nat.pow_le_pow_left c _⟩
  rw [flag,ite_eq_left]
  unfold ThreeWindows.charge
  omega

theorem full (n : Nat) : ∃ B, ∀ m ≥ B, ∃ j, block n m j = 16^n := by
  obtain ⟨u,l,z,a,f⟩ := Translate.binary_block 0 (4*n) (2^(4*n))
  refine ⟨4*n+l,fun m h => ?_⟩
  obtain ⟨j,e⟩ := prescribe z a (2560*m+2560*m)
  let r := u+2^l*j
  refine ⟨r,?_⟩
  have g (i : Nat) (p : i ≤ 2^(4*n)) : flag (2560*m) (i+2^(4*n)*r)=1 := by
    have w := f j i p
    rw [Nat.zero_add,Nat.add_comm] at w
    exact hot_start (b:=4*n+l) (by omega) (by unfold r; rw [w,e])
  have s (d : Nat) (p : d≤2^(4*n)) : total (fun x => flag (2560*m) (x+2^(4*n)*r)) 1 d = d := by
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [total,ih (by omega),g (1+d) (by omega)]
  rw [block,s _ (Nat.le_refl _),Nat.pow_mul]


/-- The exceptional block can occur inside the average itself. -/
theorem exceptional (n : Nat) (p : 2≤n) :
    ∃ B, ∀ m ≥ B, ∃ h ≥ 10240*m, ∃ j < 2^h,
      total (block n m) 0 (2^h) ≤ 3*2^h ∧
      total (block n m) 0 (2^h) + 2^h*4^n < 2^h*block n m j := by
  obtain ⟨B,f⟩ := full n
  refine ⟨B+n,fun m l => ?_⟩
  obtain ⟨j,e⟩ := f m (by omega)
  let h := 10240*m+j
  have a := average n m h (by omega) (by omega) (by unfold h; omega)
  have w : 3+4^n<16^n := by
    have u := Nat.pow_le_pow_right (by decide : 0<4) p
    have v := Nat.mul_le_mul_right (4^n) u
    rw [← Nat.mul_pow] at v
    change 4^2*4^n ≤ 16^n at v
    omega
  refine ⟨h,by unfold h; omega,j,Nat.lt_of_le_of_lt (by unfold h; omega) Nat.lt_two_pow_self,a,?_⟩
  rw [e]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_right a _) ?_
  rw [Nat.mul_comm 3,← Nat.mul_add]
  exact Nat.mul_lt_mul_of_pos_left w (Nat.pow_pos (by decide))


/-- Here the block is fixed before the observation time is chosen. -/
theorem eventual (yes : Conjecture) (n j : Nat) :
    ∃ B, ∀ m ≥ B, block n m j = 0 := by
  let N := 2^(4*n)
  obtain ⟨B,h⟩ := Forest.clears yes (N+N*j)
  refine ⟨B+1,fun m p => ?_⟩
  have g (y : Nat) (l : 0<y) (u : y≤N+N*j) : flag (2560*m) y=0 := by
    obtain ⟨b,v,e⟩ := Routes.within_run _ _ (h B (Nat.le_refl _) y l u)
    have z (s : Nat) (a : B≤s) : overlap ((2*s)*2) y=0 :=
      ThreeWindows.settled e (by omega)
    have a : ThreeWindows.charge (2560*m) y=0 := by
      unfold ThreeWindows.charge
      rw [z (2560*m) (by omega),show 4*(2560*m)=2*(5120*m) by omega,z (5120*m) (by omega),
        show 2560*m=2*(1280*m) by omega,z (1280*m) (by omega)]
    have := Nat.pow_pos (by omega : 0<2560*m) (n:=2)
    simp [flag,a,Nat.not_le_of_lt this]
  have z (r : Nat) (u : r≤N) : total (fun x => flag (2560*m) (x+N*j)) 1 r = 0 := by
    induction r with
    | zero => rfl
    | succ r ih => rw [total,ih (by omega),g _ (by omega) (by omega)]
  exact z N (Nat.le_refl N)

theorem transfer_iff : Conjecture ↔ Transfer := by
  refine ⟨fun yes L => ?_,of_transfer⟩
  obtain ⟨B,f⟩ := eventual yes L 0
  refine ⟨L,Nat.le_refl _,B+L,by omega,10240*(B+L),Nat.le_refl _,?_⟩
  rw [f _ (by omega),Nat.mul_zero]
  exact Nat.zero_le _

end Collatz.Tilt
