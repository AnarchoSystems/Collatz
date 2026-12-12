import obstructions.least.Exit

/-!
Synchronization for consecutive rise lengths at a fixed odd cofactor.
-/
namespace Collatz.Ladders
open Progressions Translate

-- One parameter J controls many affine inputs. Refine its binary
-- residue class until they have the same value at the same time.
theorem families (x a : Nat → Nat) (n : Nat) :
    ∃ u l z c : Nat, ∀ j i : Nat, i ≤ n →
      run (x i+3^(a i)*(u+2^l*j)) l = z+3^c*j := by
  induction n with
  | zero =>
    refine ⟨0,0,x 0,a 0,fun j i h => ?_⟩
    simp [show i = 0 by omega,run]
  | succ n ih =>
    obtain ⟨u,l,z,c,f⟩ := ih
    let w := x (n+1)+3^(a (n+1))*u
    let b := a (n+1)+odds w l
    have v (y d r t j : Nat) :
        run (y+3^d*(r+2^t*j)) t =
          run (y+3^d*r) t+3^(d+odds (y+3^d*r) t)*j := by
      rw [Nat.mul_add,← Nat.add_assoc,Nat.mul_left_comm (3^d) (2^t),affine,
        ← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm _ d]
    obtain ⟨p,s,e,h⟩ := merge z (run w l) c b
    refine ⟨u+2^l*p,l+s,run (z+3^c*p) s,c+odds (z+3^c*p) s,fun j i hi => ?_⟩
    rw [show u+2^l*p+2^(l+s)*j = u+2^l*(p+2^s*j) by
      rw [Nat.pow_add,Nat.mul_assoc (2^l),Nat.mul_add,Nat.add_assoc],run_add]
    by_cases q : i ≤ n
    · rw [f _ _ q,v]
    have iq : i = n+1 := by omega
    rw [iq,v,v,e,h]

theorem lift9 (k : Nat) :
    ∃ w, w%2 = 1 ∧ 9^(2^k) = 1 + (8*2^k)*w := by
  induction k with
  | zero => exact ⟨1,rfl,rfl⟩
  | succ k ih =>
    obtain ⟨w,o,e⟩ := ih
    refine ⟨w+4*(2^k*w*w),by omega,?_⟩
    rw [Nat.pow_succ,Nat.pow_mul,e,Nat.pow_two]
    grind

theorem flip_digit {p x y w : Nat} (o : w%2 = 1) (u : x%2 = 1) (h : EqMod p x y) :
    EqMod (p*2) x y ∨ EqMod (p*2) ((1+p*w)*x) y := by
  obtain ⟨a,b,e⟩ := Nat.mod_eq_mod_iff.mp h
  have t : w*x%2 = 1 := by rw [Nat.mul_mod,o,u]
  have aux (z c : Nat) (hc : z = x+p*c) (l : (a+b+c)%2 = 0) : EqMod (p*2) z y := by
    refine Nat.mod_eq_mod_iff.mpr ⟨a,(a+b+c)/2,?_⟩
    have r := congrArg (· * p) (show (a+b+c)/2*2 = a+b+c by omega)
    rw [Nat.mul_right_comm,Nat.add_mul,Nat.add_mul] at r
    rw [Nat.mul_assoc] at r
    rw [Nat.mul_comm p c] at hc
    rw [← Nat.mul_assoc]
    omega
  by_cases q : (a+b)%2 = 0
  · exact .inl (aux x 0 (by simp) (by omega))
  exact .inr (aux _ (w*x) (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]) (by omega))

theorem steer (k x y : Nat) (o : x%2 = 1) (h : EqMod 8 x y) :
    ∃ j < 2^k, EqMod (8*2^k) (9^j*x) y := by
  induction k with
  | zero => exact ⟨0,by decide,by simpa using h⟩
  | succ k ih =>
    obtain ⟨j,l,e⟩ := ih
    obtain ⟨w,p,g⟩ := lift9 k
    have u : 9^j*x%2 = 1 := by
      rw [show 9^j = 3^(2*j) by rw [Nat.pow_mul],Nat.mul_mod,odd_pow,o]
    rw [Nat.pow_succ,← Nat.mul_assoc]
    rcases flip_digit p u e with f|f
    · exact ⟨j,by omega,f⟩
    exact ⟨2^k+j,by omega,by rw [Nat.pow_add,Nat.mul_assoc (9^(2^k)),g]; exact f⟩

def Same (n x t : Nat) := ∀ i ≤ n, run (3^i*x-1) t = run (x-1) t

theorem template (r n : Nat) (p : 0 < r) :
    ∃ y t : Nat, EqMod 8 y r ∧
      ∀ x ≥ y, EqMod (8*2^t) x y → Same n x (3+t) := by
  let v (i : Nat) := 3^i*r-1
  let b (i : Nat) := i+odds (v i) 3
  have g (i j : Nat) : run (3^i*(r+8*j)-1) 3 = run (v i) 3+3^(b i)*j := by
    have := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3) (n:=i)) p
    have e : 3^i*(r+8*j)-1 = v i + 2^3*(3^i*j) := by
      unfold v
      rw [Nat.mul_add,Nat.mul_left_comm (3^i) 8]
      omega
    rw [e,affine,← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm _ i]
  obtain ⟨u,t,z,c,f⟩ := families (fun i => run (v i) 3) b n
  refine ⟨r+8*u,t,by simp [EqMod,Nat.add_mul_mod_self_left],fun x l e => ?_⟩
  obtain ⟨j,h⟩ := (EqMod.diff l).mp e
  have w : x = r+8*(u+2^t*j) := by
    rw [Nat.mul_add,← Nat.mul_assoc]
    omega
  have aux (i : Nat) (hi : i ≤ n) : run (3^i*x-1) (3+t) = z+3^c*j := by
    rw [w,run_add,g]
    exact f j i hi
  intro i hi
  exact (aux i hi).trans (by simpa using (aux 0 (Nat.zero_le _)).symm)

theorem uniform (n R : Nat) :
    ∃ D, ∀ r : Nat, 0 < r → r ≤ R →
      ∀ x ≥ D, x%2 = 1 → EqMod 8 x r → ∃ j ≤ D, Same n (9^j*x) D := by
  induction R with
  | zero => exact ⟨0,fun _ _ _ => by omega⟩
  | succ R ih =>
    obtain ⟨A,f⟩ := ih
    obtain ⟨y,t,h,g⟩ := template (R+1) n (by omega)
    let D := A+y+2^t+(3+t)
    have pt : 0 < 2^t := Nat.pow_pos (by decide)
    have extend {z s : Nat} (e : Same n z s) (l : s ≤ D) : Same n z D := by
      obtain ⟨w,b⟩ := Nat.exists_eq_add_of_le l
      intro i hi
      rw [b,run_add,run_add (z-1),e i hi]
    refine ⟨D,fun r p l x big o q => ?_⟩
    by_cases v : r ≤ R
    · obtain ⟨j,a,b⟩ := f r p v x (by unfold D at big; omega) o q
      exact ⟨j,by unfold D; omega,extend b (by unfold D; omega)⟩
    have eq : r = R+1 := by omega
    subst r
    obtain ⟨j,a,b⟩ := steer t x y o (q.trans h.symm)
    have := Nat.le_mul_of_pos_left x (Nat.pow_pos (by decide : 0 < 9) (n:=j))
    exact ⟨j,by unfold D; omega,extend (g _ (by unfold D at big; omega) b)
      (by unfold D; omega)⟩

/-- The window and the waiting time after the climb depend only on n,
uniformly over odd cofactors m and starting exponents B. -/
theorem consecutive (n : Nat) :
    ∃ D : Nat, ∀ m B : Nat, m%2 = 1 →
      ∃ a, B ≤ a ∧ a ≤ B+3*D ∧ ∀ i ≤ n,
        run (2^(a+i)*m-1) (a+i+D) = run (2^a*m-1) (a+D) := by
  obtain ⟨D,f⟩ := uniform n 7
  refine ⟨D,fun m B o => ?_⟩
  let x := 3^(B+D)*m
  have p : 0 < m := by omega
  have odd : x%2 = 1 := by unfold x; rw [Nat.mul_mod,odd_pow,o]
  have big : D ≤ x := by
    have := Nat.lt_two_pow_self (n:=B+D)
    have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (B+D)
    have : 3^(B+D) ≤ x := Nat.le_mul_of_pos_right _ p
    omega
  obtain ⟨j,l,w⟩ := f (x%8) (by omega) (by omega) x big odd (by unfold EqMod; rw [Nat.mod_mod])
  let a := B+D+2*j
  have e : 9^j*x = 3^a*m := by
    unfold a x
    rw [Nat.pow_add 3 (B+D),Nat.pow_mul, Nat.mul_comm (3^(B+D)) ((3^2)^j),Nat.mul_assoc]
  rw [e] at w
  refine ⟨a,by unfold a; omega,by unfold a; omega,fun i hi => ?_⟩
  rw [run_add _ (a+i),run_add _ a D,(climb _ _ p).1,(climb _ _ p).1,
    Nat.add_comm a i,Nat.pow_add,Nat.mul_assoc]
  exact w i hi

end Collatz.Ladders
