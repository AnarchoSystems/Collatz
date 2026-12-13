import Collatz.Tracking

namespace Collatz.Range

variable {m x y k t : Nat}

def present (m x : Nat) := decide (m≤x ∧ x≤3*m)
def departure (m x : Nat) := if present m x && !present m (step x) then 1 else 0
def inside (m x : Nat) : Nat → Bool
  | 0 => present m x
  | k+1 => present m x && inside m (step x) k

theorem stays_iff : inside m x k ↔ ∀ i≤k, m≤run x i ∧ run x i≤3*m := by
  induction k generalizing x with
  | zero => simp [inside,present,run]
  | succ k ih =>
    rw [inside,Bool.and_eq_true,ih]
    simp only [present,decide_eq_true_eq]
    constructor
    · rintro ⟨a,b⟩ (_|i) l
      · exact a
      exact b i (by omega)
    exact fun h => ⟨h 0 (Nat.zero_le _),fun i l => h (i+1) (by omega)⟩

theorem residents (width : 2*m<2^k) (xs : List Nat) (f : xs.Nodup) :
    (xs.filter (fun y => inside m y k)).length ≤ k+1 := by
  let ys := xs.filter (fun y => inside m y k)
  have d : (ys.map (fun y => tallyResidue y k)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (f.filter _)
    intro x y a b ne e
    have u := stays_iff.mp (List.mem_filter.mp a).2
    have v := stays_iff.mp (List.mem_filter.mp b).2
    have h : Track x y k := by
      intro i l
      have := u i l
      have := v i l
      omega
    have z := h.parity e
    have r : m≤x ∧ x≤3*m := u 0 (Nat.zero_le _)
    have s : m≤y ∧ y≤3*m := v 0 (Nat.zero_le _)
    rcases Nat.lt_or_gt_of_ne ne with l|l
    · have := Nat.le_of_dvd (by omega : 0<y-x) (Factors.divides (Nat.le_of_lt l) z)
      omega
    have := Nat.le_of_dvd (by omega : 0<x-y) (Factors.divides (Nat.le_of_lt l) z.symm)
    omega
  have sub : ys.map (fun y => tallyResidue y k) ⊆ List.range (k+1) := by
    intro z hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    exact List.mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos k))
  simpa only [ys,List.length_map,List.length_range] using d.length_le_of_subset sub

def exits (m x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => departure m x + exits m (step x) k

theorem leave (p : present m x) (h : inside m x k=false) : 0<exits m x k := by
  induction k generalizing x with
  | zero => rw [inside,p] at h; contradiction
  | succ k ih =>
    rw [inside,p,Bool.true_and] at h
    rw [exits]
    cases q : present m (step x) with
    | false => simp [departure,p,q]; omega
    | true => have := ih q h; omega

theorem charge (m k : Nat) (xs : List Nat) :
    (xs.filter (present m)).length ≤ (xs.filter (fun y => inside m y k)).length +
      total xs (fun y => exits m y k) := by
  induction xs with
  | nil => simp [total]
  | cons y ys ih =>
    unfold total at *
    rw [List.filter_cons,List.filter_cons,List.map_cons,List.sum_cons]
    cases p : present m y <;> cases u : inside m y k <;>
      simp only [ite_true,Bool.false_eq_true,ite_false,List.length_cons] <;> try omega
    have := leave p u
    omega

theorem exit_count (ret : run x t=x) (m k : Nat) :
    total (states x t) (fun y => exits m y k)=k*total (states x t) (departure m) := by
  induction k with
  | zero => simp [exits,total,zero_sum]
  | succ k ih =>
    simp only [exits]
    rw [add_total]
    have w := shift_total ret (fun y => exits m y k) 1
    simp only [run] at w
    rw [w,ih,Nat.succ_mul,Nat.add_comm]

theorem dwell (width : 2*m<2^k) (ret : run x t=x) (fresh : Fresh x t) :
    ((states x t).filter (present m)).length ≤ k+1+k*total (states x t) (departure m) := by
  have f : (states x t).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro i j _ h a
    exact fresh i j a (List.mem_range.mp h)
  have e := charge m k (states x t)
  rw [exit_count ret] at e
  exact Nat.le_trans e (Nat.add_le_add_right (residents width _ f) _)

end Collatz.Range
