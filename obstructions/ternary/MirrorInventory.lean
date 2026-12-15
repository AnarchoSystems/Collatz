import obstructions.ternary.Spacing

/-! A mirror node at depth 3m encodes the ordinary state and the
offset in its odd clock after the shared parity segment. -/

namespace Collatz.Maximal.Inventory

def Code (w m z D : Nat) : Prop :=
  Mirror.run z (3*m) = 5 ∧
  ∃ t a, a + Mirror.odds z (3*m) = 2*m ∧
    run w t + z = 3^a * 5 ∧ odds w t = D+a

theorem encode {w i r u m : Nat}
    (sum : u + run w i = 2^r * 5)
    (hit : Mirror.run u (3*m+r) = 5) (wt : Mirror.odds u (3*m+r) = 2*m) :
    Code w m (Mirror.run u r) (odds w i) := by
  have p := floor5 (t:=0) hit
  rw [Nat.add_comm] at sum
  have e := complement_run sum (by omega)
  have f := complement_odds sum (by omega)
  rw [Nat.add_comm, Mirror.run_add] at hit
  rw [Nat.add_comm, Mirror.odds_add] at wt
  refine ⟨hit, i+r, Mirror.odds u r, wt, ?_, ?_⟩
  · rw [run_add, e]
  · rw [odds_add, f]

theorem unique {w m z D E : Nat} (distinct : ∀ i j, run w i = run w j → i=j)
    (left : Code w m z D) (right : Code w m z E) : D=E := by
  obtain ⟨_,i,a,ha,hi,oi⟩ := left
  obtain ⟨_,j,b,hb,hj,oj⟩ := right
  have ab : a=b := by omega
  subst b
  have ij := distinct i j (by omega)
  subst j
  omega

theorem fromSuccess {D H : Nat} (hd : 0<D) (hs : Success H D) :
    ∃ w m z, 0<w ∧ w ≤ seeds H ∧ Code w m z D := by
  obtain ⟨w,hw,p,⟨i,r,u,m,o,e,h,t,_⟩,_⟩ := support hd hs
  exact ⟨w,m,Mirror.run u r,p,hw,o ▸ encode e h t⟩

end Collatz.Maximal.Inventory
