import Collatz.Fiber
import Collatz.ABC

/-! A scale restriction on the factory. A return must visit a small
state. Counting the possible states and return times bounds the number
of distinct starts, even if the return time is not the least period. -/
namespace Collatz.Capacity
open Family

theorem charge {b x y m : Nat} (o : b%2=1) (w : List Bool) (tr : trace b x w y)
    (floor : ∀ i < w.length, m ≤ runB b x i) :
    3*m*Family.correction w ≤ count w * (2^w.length*y) := by
  induction w generalizing x with
  | nil => simp [Family.correction]
  | cons h w ih =>
    rw [trace] at tr
    have low : m≤x := floor 0 (Nat.succ_pos _)
    have z := ih tr.2 (fun i l => floor (i+1) (Nat.succ_lt_succ l))
    have step : 3*m*h.toNat*3^count w ≤ 2*(2^w.length*y) := by
      cases h with
      | false => simp
      | true =>
        have e : 3*m ≤ 2*stepB b x := by
          have : x%2=1 := tr.1
          unfold stepB
          split <;> omega
        rw [Bool.toNat_true,Nat.mul_one,affine_trace o w tr.2,Nat.mul_add]
        apply Nat.le_trans (Nat.mul_le_mul_right _ e)
        apply Nat.le_trans _ (Nat.le_add_right ..)
        exact Nat.le_of_eq (by ac_rfl)
    rw [Family.correction,count,List.length_cons,Nat.pow_succ',Nat.mul_add,Nat.add_mul,
        Nat.mul_assoc 2,Nat.add_comm (h.toNat * _)]
    apply Nat.add_le_add
    · rw [Nat.mul_left_comm, Nat.mul_left_comm (count w)]
      exact Nat.mul_le_mul_left _ z
    rw [← Nat.mul_assoc]
    cases h with
    | true => simpa using step
    | false => simp

theorem visit {b x D : Nat} (o : b%2=1) (px : 0<x) (w : List Bool)
    (tr : trace b x w x) (eq : 2^w.length = 3^count w + D) (pd : 0<D) :
    ∃ i < w.length, 3*D*runB b x i ≤ b*count w*2^w.length := by
  let m := b*count w*2^w.length / (3*D) + 1
  have pos : 0<3*D := by omega
  apply Classical.byContradiction
  intro no
  have floor (i : Nat) (l : i<w.length) : m ≤ runB b x i := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.mul_comm _ (3*D)]
    exact Nat.lt_of_not_ge (fun h => no ⟨i,l,h⟩)
  have f := affine_trace o w tr
  rw [eq,Nat.add_mul] at f
  have e : D*x=b*Family.correction w := Nat.add_left_cancel f
  have z := Nat.mul_le_mul_left b (charge o w tr floor)
  rw [Nat.mul_left_comm b,← e,
      show 3*m*(D*x) = (3*D*m)*x by ac_rfl,
      show b*(count w*(2^w.length*x)) = b*count w*2^w.length*x by ac_rfl] at z
  exact Nat.not_le_of_lt (Nat.lt_mul_div_succ _ pos) (Nat.le_of_mul_le_mul_right z px)

/-- Upper bound on any collection of different starts with a common
translation, length and odd count. -/
theorem capacity {b t a D : Nat} (o : b%2=1)
    (eq : 2^t=3^a+D) (pd : 0<D) (X : List Nat) (nd : X.Nodup)
    (all : ∀ x ∈ X, 0<x ∧ ∃ w, trace b x w x ∧ w.length=t ∧ count w=a) :
    X.length ≤ (b*a*2^t / (3*D))*t := by
  let B := b*a*2^t / (3*D)
  let Y := (List.range B).flatMap fun j =>
    (List.range t).map fun k => runB b (j+1) (k+1)
  have size : Y.length=B*t := by
    simp [Y,List.length_flatMap,List.map_const',List.sum_replicate_nat]
  rw [← size]
  apply nd.length_le_of_subset
  intro x hx
  obtain ⟨px,w,tr,l,u⟩ := all x hx
  obtain ⟨i,lt,h⟩ := visit o px w tr (by rw [l,u,eq]) pd
  rw [l] at lt
  rw [u,l] at h
  have cyc : runB b x t=x := by rw [← l]; exact returns _ tr
  let y := runB b x i
  have back : runB b y (t-i)=x := by
    unfold y; rw [← Pump.run_add,Nat.add_sub_of_le (by omega),cyc]
  have py : 0<y := Nat.pos_of_mul_pos_left (Nat.lt_of_lt_of_le px (Pump.decay b x i))
  have small : y≤B := (Nat.le_div_iff_mul_le (by omega : 0<3*D)).mpr
    (by rw [Nat.mul_comm]; exact h)
  simp only [Y,List.mem_flatMap,List.mem_range,List.mem_map]
  refine ⟨y-1,by omega,t-i-1,by omega,?_⟩
  rw [Nat.sub_add_cancel py,Nat.sub_add_cancel (by omega : 1≤t-i)]
  exact back

/-- Clear the floor. A large return set forces a large translation
unless the power gap is correspondingly small. -/
theorem budget {b t a D : Nat} (o : b%2=1)
    (eq : 2^t=3^a+D) (pd : 0<D) (X : List Nat) (nd : X.Nodup)
    (all : ∀ x ∈ X, 0<x ∧ ∃ w, trace b x w x ∧ w.length=t ∧ count w=a) :
    3*X.length*D ≤ b*a*t*2^t := by
  have h := Nat.mul_le_mul_right (3*D) (capacity o eq pd X nd all)
  rw [Nat.mul_right_comm _ t] at h
  apply Nat.le_trans (Nat.le_of_eq (show 3*X.length*D=X.length*(3*D) by ac_rfl))
  rw [Nat.mul_right_comm (b*a) t]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..))

/-- The gap hypothesis is the only Diophantine input. It follows
from abc for 3^a + D = 2^t, or for sufficiently large t from a
polynomial lower bound on D/2^t. -/
theorem small_translation {b t a D q K : Nat} (o : b%2=1)
    (eq : 2^t=3^a+D) (pd : 0<D) (X : List Nat) (nd : X.Nodup)
    (all : ∀ x ∈ X, 0<x ∧ ∃ w, trace b x w x ∧ w.length=t ∧ count w=a)
    (gap : (2^t)^q ≤ K*D^(q+1)) :
    (3*X.length)^(q+1) ≤ K*(b*a*t)^(q+1)*2^t := by
  have h := Nat.pow_le_pow_left (budget o eq pd X nd all) (q+1)
  rw [Nat.mul_pow _ D,Nat.mul_pow _ (2^t),Nat.pow_succ (2^t)] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos pd : 0<D^(q+1))
  apply Nat.le_trans h
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ gap))
  exact Nat.le_of_eq (by ac_rfl)

/-- The gap input supplied by `Diophantine.ABC q B` applied to
3^a + D = 2^t. With the external discharge in optional/oai-abc this
holds for every q with some B. -/
theorem abc_gap {t a D q B : Nat} (abc : Diophantine.ABC q B)
    (eq : 2^t=3^a+D) (pd : 0<D) : (2^t)^q ≤ (B*6^(q+1))*D^(q+1) := by
  have h := Diophantine.powers (a:=a) (t:=t) (M:=1) (K:=D) (U:=1) abc
    (by decide) pd (by rw [eq]; omega)
  rw [Nat.mul_one,Nat.mul_one,Nat.mul_one] at h
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact h

/-- Under abc the count of return starts needs no separate gap input. -/
theorem abc_translation {b t a D q B : Nat} (abc : Diophantine.ABC q B) (o : b%2=1)
    (eq : 2^t=3^a+D) (pd : 0<D) (X : List Nat) (nd : X.Nodup)
    (all : ∀ x ∈ X, 0<x ∧ ∃ w, trace b x w x ∧ w.length=t ∧ count w=a) :
    (3*X.length)^(q+1) ≤ (B*6^(q+1))*(b*a*t)^(q+1)*2^t :=
  small_translation o eq pd X nd all (abc_gap abc eq pd)

/-- Applies to any return set in the stated gap range, with no
assumption about how the translation was selected. -/
theorem relative_gap {b t a D K : Nat} (o : b%2=1)
    (eq : 2^t=3^a+D) (pd : 0<D) (X : List Nat) (nd : X.Nodup)
    (all : ∀ x ∈ X, 0<x ∧ ∃ w, trace b x w x ∧ w.length=t ∧ count w=a)
    (gap : 2^t ≤ K*D) :
    3*X.length ≤ b*a*t*K := by
  apply Nat.le_of_mul_le_mul_right _ pd
  rw [Nat.mul_assoc (b*a*t)]
  exact Nat.le_trans (budget o eq pd X nd all) (Nat.mul_le_mul_left _ gap)

/-- A finite scale test for any proposed replacement factory that
retains a fixed relative gap and supplies H ≤ cost · #starts. -/
theorem demand {b t a D cost H K : Nat} (o : b%2=1)
    (eq : 2^t=3^a+D) (pd : 0<D) (X : List Nat) (nd : X.Nodup)
    (all : ∀ x ∈ X, 0<x ∧ ∃ w, trace b x w x ∧ w.length=t ∧ count w=a)
    (gap : 2^t ≤ K*D) (many : H ≤ cost*X.length) :
    3*H ≤ cost*(b*a*t*K) := by
  apply Nat.le_trans (Nat.mul_le_mul_left 3 many)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul_left cost (relative_gap o eq pd X nd all gap)

end Collatz.Capacity
