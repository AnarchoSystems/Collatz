import obstructions.density.TopBit
import obstructions.density.Delay

/-!
Count early meetings for highest-bit pairs by encoding the endpoint
and bounding the size of its inverse tree.
-/
namespace Collatz.TopDelay
open TopBit Compression Horizon Boundaries

def tag (x : Nat) := (x%4+1)/2

theorem tagged {x y : Nat} (h : run x 2 = run y 2) (e : tag x = tag y) : x=y := by
  simp only [run,step] at h
  unfold tag at e
  split at h <;> split at h <;> split at h <;> split at h <;> omega

theorem tree (n : Nat) (xs : List Nat) (d : xs.Nodup)
    (h : Same xs (fun x => run x (2*n))) : xs.length ≤ 3^n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => simp
      | cons y ys =>
        have e : x=y := h x (by simp) y (by simp)
        exact False.elim ((List.nodup_cons.mp d).1 (by simp [e]))
  | succ n ih =>
    rw [Nat.pow_succ']
    apply bins (fun x => tag (run x (2*n))) 3 _ _ d (by intro x _; unfold tag; omega)
    intro l sub nd t
    apply ih l nd
    intro x hx y hy
    have w : run x (2*(n+1)) = run y (2*(n+1)) := h x (sub hx) y (sub hy)
    rw [Nat.mul_succ,run_add,run_add y] at w
    exact tagged w (t x hx y hy)

theorem spread {u v t : Nat} (a : odds u t = odds v t)
    (b : run u t = run v t) : v ≤ u+2^t := by
  have w := exact_run v t
  rw [← b,exact_run,← a] at w
  have e := Delay.err_bound u t
  rw [Nat.mul_comm (2^t)] at e
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<3) (n:=odds u t))
  rw [Nat.mul_add]
  rw [Nat.mul_add,Nat.mul_add _ v] at w
  omega


theorem parallel {u D t i j : Nat} (l : i≤t) (r : j≤t) (p : 2^t < D)
    (a : run u i = run (u+D) j) (q : Nat) (b : run (u+2^t*q) i = run (u+2^t*q+D) j) :
    q = 0 := by
  by_cases z : q=0
  · exact z
  rw [Nat.add_right_comm u] at b
  change line u t i q = line (u+D) t j q at b
  rw [line_eq _ _ _ _ l,line_eq _ _ _ _ r,a] at b
  have e := Nat.eq_of_mul_eq_mul_right (show 0<q by omega) (Nat.add_left_cancel b)
  have aux (x y m n : Nat) (h : 3^x*2^m = 3^y*2^n) : n ≤ m := by
    apply Nat.le_of_not_gt
    intro w
    obtain ⟨s,h'⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt w)
    rw [h',Nat.pow_add,Nat.pow_succ] at h
    have w : 3^x*2^m = (3^y*2^s*2)*2^m := h.trans (by ac_rfl)
    have f := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0<2) (n:=m)) w
    have := odd_pow x
    omega
  have := aux _ _ _ _ e
  have := aux _ _ _ _ e.symm
  have w : i=j := by omega
  subst j
  have g := Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0<2) (n:=t-i)) e
  have h : odds u i = odds (u+D) i := by
    rcases Nat.lt_trichotomy (odds u i) (odds (u+D) i) with h|h|h
    · exact False.elim (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide) h) g)
    · exact h
    · exact False.elim (Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide) h) g)
  have := spread h a
  have := Nat.pow_le_pow_right (by decide : 0<2) l
  omega


theorem recover_u {D t i j u v : Nat} (l : i≤t) (r : j≤t) (a : run u i = run (u+D) j)
    (b : run v i = run (v+D) j) (p : u < 3*D) (q : v < 3*D)
    (e : u%(3*2^t)=v%(3*2^t)) : u=v := by
  by_cases small : D ≤ 2^t
  · rw [Nat.mod_eq_of_lt (by omega : u < 3*2^t),Nat.mod_eq_of_lt (by omega : v < 3*2^t)] at e
    exact e
  have one {x y : Nat} (s : x ≤ y) (f : run x i = run (x+D) j)
      (g : run y i = run (y+D) j) (h : y%(3*2^t) = x%(3*2^t)) : x=y := by
    obtain ⟨z,hz⟩ := (Progressions.EqMod.diff s).mp h
    have d : y=x+2^t*(3*z) := by
      rw [Nat.mul_comm 3 (2^t),Nat.mul_assoc] at hz
      omega
    rw [d] at g
    have w := parallel l r (by omega : 2^t<D) f (3*z) g
    rw [w,Nat.mul_zero,Nat.add_zero] at d
    exact d.symm
  rcases Nat.le_total u v with h|h
  · exact one h a b e.symm
  · exact (one h b a e).symm

def Witness (k t x : Nat) (c : Nat × Nat) :=
  c.1 ≤ t ∧ c.2 ≤ t ∧ run (run x k) c.1 = run (run x k + 3^odds x k) c.2

open Classical in
noncomputable def clock (k t x : Nat) : Nat × Nat :=
  if h : ∃ c, Witness k t x c then h.choose else (0,0)

theorem cert {k t x : Nat} (h : meet k t x = true) :
    Witness k t x (clock k t x) := by
  simp only [meet,joins,List.any_eq_true,List.mem_range,beq_iff_eq] at h
  obtain ⟨i,l,j,r,e⟩ := h
  have w : ∃ c, Witness k t x c := ⟨(i,j),Nat.le_of_lt_succ l,Nat.le_of_lt_succ r,e⟩
  rw [clock,dite_eq_left w]
  exact w.choose_spec

theorem count (n t : Nat) (xs : List Nat) (nd : xs.Nodup)
    (g : ∀ x ∈ xs, x < 2^(2*n) ∧ meet (2*n) t x = true) :
    xs.length ≤ (2*n+1)*(3*2^t*((t+1)*((t+1)*3^n))) := by
  let k := 2*n
  have h (x) (hx : x ∈ xs) := cert (g x hx).2
  apply bins (fun x => odds x k) _ _ _ nd (fun x _ => Nat.lt_succ_of_le (odds_le ..))
  intro a sa da ha
  apply bins (fun x => run x k%(3*2^t)) _ _ _ da (fun x _ => Nat.mod_lt _ (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))))
  intro b sb db hb
  apply bins (fun x => (clock k t x).1) _ _ _ db (fun x hx => Nat.lt_succ_of_le (h x (sa (sb hx))).1)
  intro c sc dc hc
  apply bins (fun x => (clock k t x).2) _ _ _ dc (fun x hx => Nat.lt_succ_of_le (h x (sa (sb (sc hx)))).2.1)
  intro d sd dd hd
  apply tree n d dd
  intro x hx y hy
  have X := sa (sb (sc (sd hx)))
  have Y := sa (sb (sc (sd hy)))
  have e : odds x k = odds y k := ha x (sb (sc (sd hx))) y (sb (sc (sd hy)))
  have f : (clock k t x).1 = (clock k t y).1 := hc x (sd hx) y (sd hy)
  have w : (clock k t x).2 = (clock k t y).2 := hd x hx y hy
  have v := Delay.upper x k (Nat.le_of_lt (g x X).1)
  have u := Delay.upper y k (Nat.le_of_lt (g y Y).1)
  have z : run (run x k) (clock k t x).1 = run (run x k + 3^odds x k) (clock k t x).2 :=
    (h x X).2.2
  rw [e,f,w] at z
  rw [e] at v
  exact recover_u (h y Y).1 (h y Y).2.1 z (h y Y).2.2 v u (hb x (sc (sd hx)) y (sc (sd hy)))


theorem budget (n t : Nat) (p : 512 ≤ n) (l : 4*t ≤ n) :
    2^(n/64)*((2*n+1)*(3*2^t*((t+1)*((t+1)*3^n)))) ≤ 2^(2*n) := by
  let j := n/64
  have a : n < 64*2^j := by
    have := Nat.lt_two_pow_self (n:=j)
    unfold j at *
    omega
  have b : 2*n+1 ≤ 2^8*2^j := by omega
  have c : t+1 ≤ 2^6*2^j := by omega
  have w := Nat.mul_le_mul_left (2^j) (Nat.mul_le_mul b
    (Nat.mul_le_mul (Nat.mul_le_mul_right (2^t) (by decide : 3≤2^2))
    (Nat.mul_le_mul c (Nat.mul_le_mul c (Nat.le_refl (3^n))))))
  refine Nat.le_trans w ?_
  have h : (8+6+6+2+j+j+j+j+t)*8 ≤ n*3 := by unfold j; omega
  suffices 2^(8+6+6+2+j+j+j+j+t)*3^n ≤ 2^(2*n) by
    refine Nat.le_trans (Nat.le_of_eq ?_) this
    simp only [Nat.pow_add]
    ac_rfl
  apply Nat.le_of_not_gt
  intro e
  have z := Nat.pow_lt_pow_left e (by decide : (8:Nat) ≠ 0)
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,
    Nat.mul_comm n 8,Nat.pow_mul 3,show 2*n*8=16*n by omega,Nat.pow_mul 2 16] at z
  have u := Nat.pow_le_pow_right (by decide : 0<2) h
  rw [Nat.mul_comm n 3,Nat.pow_mul 2 3] at u
  have v := Nat.mul_le_mul_right ((3^8)^n) u
  rw [← Nat.mul_pow] at v
  exact Nat.not_lt_of_ge (Nat.le_trans v (Nat.pow_le_pow_left (by decide) _)) z

def early (k t : Nat) := (List.range (2^k)).filter (meet k t)

theorem few (n t : Nat) (p : 512 ≤ n) (l : 4*t ≤ n) :
    2^(n/64)*(early (2*n) t).length ≤ 2^(2*n) := by
  have h := count n t (early (2*n) t) (List.nodup_range.sublist (List.filter_sublist ..))
    (fun x hx => by simpa [early] using hx)
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) (budget n t p l)

theorem partition (k t : Nat) : (early k t).length + misses k t = 2^k := by
  suffices ∀ m : Nat, ((List.range m).filter (meet k t)).length + total (miss k t) 0 m = m
    from this _
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ,List.filter_append,List.length_append,total,Nat.zero_add]
    cases e : meet k t m <;> simp [miss,e] at * <;> omega


theorem deadline (k t C : Nat) (l : 1024 ≤ k) (p : 0<C)
    (test : C*k*(3*misses k t + misses (k+1) t) < 2^k) : k < 8*t := by
  apply Nat.lt_of_not_ge
  intro small
  have b := Nat.mul_le_mul_right k p
  have h := Nat.le_trans
    (Nat.mul_le_mul_right (3*misses k t + misses (k+1) t) (show 2 ≤ C*k by omega))
    (Nat.le_of_lt test)
  let n := (k+1)/2
  have u : 2*n=k ∨ 2*n=k+1 := by unfold n; omega
  have w := few n t (by omega) (by omega)
  have f := Nat.mul_le_mul_right (early (2*n) t).length
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1 ≤ n/64))
  have g : 2^(2*n) ≤ 2*misses (2*n) t := by
    have := partition (2*n) t
    omega
  rcases u with a|a
  · rw [a] at g; omega
  · rw [a,Nat.pow_succ] at g
    have := Nat.pow_pos (by decide : 0<2) (n:=k)
    omega

end Collatz.TopDelay
