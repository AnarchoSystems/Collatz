import obstructions.least.FirstPair

/-!
Compare a rise with the rise starting one binary digit earlier.
The lengths may be arbitrarily large. After the rises only the two
values 3z-1 and z-1 matter.
-/
namespace Collatz.Exit
open Gaps Progressions

def Least (n : Nat) := Bad n ∧ ∀ j < n, ¬ Bad j

theorem least_exists (no : ¬ Conjecture) : ∃ n, Least n := by
  obtain ⟨X,f⟩ := first_exists no
  have b := f.1.1
  generalize X-2 = n at b
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ j < n, Bad j
    · obtain ⟨j,l,w⟩ := h
      exact ih j l w
    exact ⟨n,b,fun j l w => h ⟨j,l,w⟩⟩

variable {n a m : Nat}

theorem Least.odd (f : Least n) : n%2 = 1 := by
  have := f.1.large
  by_cases e : n%2 = 0
  · have s : step n = n/2 := by unfold step; split <;> omega
    exact (f.2 _ (by omega : step n < n) (f.1.runBad 1)).elim
  omega

theorem compare (a m t : Nat) (p : 0 < m)
    (e : run (3*(3^a*m)-1) t = run (3^a*m-1) t) :
    run (2^(a+1)*m-1) (a+1+t) = run (2^a*m-1) (a+t) := by
  rw [run_add,run_add _ a t,(climb _ _ p).1,(climb _ _ p).1,
    Nat.pow_succ',Nat.mul_assoc,e]

theorem Least.avoid (f : Least n) (p : 0 < m) (r : n+1 = 2^(a+1)*m) :
    ∀ t, run (3*(3^a*m)-1) t ≠ run (3^a*m-1) t := by
  intro t h
  have e := compare a m t p h
  rw [← r,Nat.add_sub_cancel] at e
  have := f.1.large
  rw [Nat.pow_succ',Nat.mul_assoc] at r
  exact f.2 (2^a*m-1) (by omega) ((f.1.runBad _).back (by omega) e.symm)

theorem shortcut (z : Nat) (h : z%4 = 3) :
    run (3*z-1) 2 = run (z-1) 2 := by
  simp only [run,step]
  split <;> split <;> split <;> split <;> omega

theorem Least.single (f : Least n) {b u : Nat} (o : m%2 = 1)
    (r : n+1 = 2^(a+1)*m) (e : 3^(a+1)*m = 2^b*u+1) (hb : 0 < b) : b = 1 := by
  by_cases l : b ≥ 2
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.pow_add 2 2 d,Nat.mul_assoc (2^2),Nat.pow_succ',Nat.mul_assoc 3] at e
    exact (f.avoid (by omega) r 2 (shortcut _ (by omega))).elim
  omega

/-- The immediate shortcut does not exhaust the single-halving case.
Here 3*z is 43 modulo 256 and the paths meet in eight more steps. -/
theorem later (z : Nat) (h : z%256 = 185) :
    run (3*z-1) 8 = run (z-1) 8 := by
  rw [show 3*z-1 = 554+2^8*(3*(z/256)) by omega,
      show z-1 = 184+2^8*(z/256) by omega,affine,affine]
  change 20+3^2*(3*(z/256)) = 20+3^3*(z/256)
  omega

theorem Least.exit (f : Least n) (p : 0 < m) (o : m%2 = 1)
    (r : n+1 = 2^(a+1)*m) :
    (3^a*m)%4 = 1 ∧ (3^a*m)%256 ≠ 185 ∧
    ∀ t, run (3*(3^a*m)-1) t ≠ run (3^a*m-1) t := by
  have w : (3^a*m)%2 = 1 := by rw [Nat.mul_mod,odd_pow,o]
  have e : (3^a*m)%4 ≠ 3 := fun h => f.avoid p r 2 (shortcut _ h)
  exact ⟨by omega,fun h => f.avoid p r 8 (later _ h),f.avoid p r⟩

end Collatz.Exit
