import obstructions.neighbors.Return

/-!
Synchronize affine families by choosing more low bits of the common
parameter. Each meeting we construct persists on an arithmetic progression.
-/
namespace Collatz.Translate
open Horizon Return

def Merge (x y a b : Nat) := ∃ j t : Nat,
  run (x+3^a*j) t = run (y+3^b*j) t ∧
  a + odds (x+3^a*j) t = b + odds (y+3^b*j) t

variable {x y a b : Nat}

theorem Merge.symm (h : Merge x y a b) : Merge y x b a := by
  obtain ⟨j,t,e,f⟩ := h
  exact ⟨j,t,e.symm,f.symm⟩

theorem pull (i t : Nat)
    (h : Merge (run (x+3^a*i) t) (run (y+3^b*i) t)
      (a+odds (x+3^a*i) t) (b+odds (y+3^b*i) t)) : Merge x y a b := by
  obtain ⟨j,u,e,f⟩ := h
  refine ⟨i+2^t*j,t+u,?_⟩
  have w (z c : Nat) : z+3^c*(i+2^t*j) = z+3^c*i+2^t*(3^c*j) := by
    rw [Nat.mul_add,Nat.mul_left_comm (3^c) (2^t),Nat.add_assoc]
  have v (c d : Nat) : 3^d*(3^c*j) = 3^(c+d)*j := by
    rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm d]
  simp only [w,run_add _ t u,odds_add _ t u,affine,shift_odds,v,← Nat.add_assoc]
  exact ⟨e,f⟩

theorem pick (x a r : Nat) (l : r < 8) : ∃ j, (x+3^a*j)%8 = r := by
  have u : 3^a * 3^a % 8 = 1 := by
    rw [← Nat.mul_pow]
    induction a with
    | zero => rfl
    | succ a ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  refine ⟨3^a*(8+r-x%8),?_⟩
  rw [← Nat.mul_assoc,Nat.add_mod,Nat.mul_mod,u,Nat.one_mul]
  omega

theorem one (x a : Nat) : Merge x (x+1) a a := by
  obtain ⟨i,e⟩ := pick x a 4 (by decide)
  refine ⟨i,3,?_⟩
  rw [Nat.add_right_comm x 1]
  have w : x+3^a*i = 4+2^3*((x+3^a*i)/8) := by omega
  generalize x+3^a*i = z at *
  rw [w,Nat.add_right_comm 4,affine,affine,shift_odds,shift_odds]
  exact ⟨rfl,rfl⟩

theorem small (x y : Nat) (p : x+1 < y)
    (e : (x%2 = 0 ∧ y%2 = 0) ∨ (x%4 = 1 ∧ y%4 = 2) ∨ (x%4 = 2 ∧ y%4 = 1)) :
    ∃ t ≤ 2, odds x t = odds y t ∧ run x t ≤ run y t ∧ run y t - run x t < y-x := by
  rcases e with h|h
  · refine ⟨1,by decide,?_⟩
    simp only [odds,run,step]; split <;> split <;> omega
  refine ⟨2,by decide,?_⟩
  have w (n : Nat) (l : n%4 = 1 ∨ n%4 = 2) :
      odds n 2 = 1 ∧ 3*n+1 ≤ 4*run n 2 ∧ 4*run n 2 ≤ 3*n+2 := by
    simp only [odds,run,step]
    split <;> split <;> omega
  have := w x (by omega)
  have := w y (by omega)
  omega

theorem parallel_le (x y a : Nat) (le : x ≤ y) : Merge x y a a := by
  by_cases eq : x = y
  · subst y; exact ⟨0,0,rfl,rfl⟩
  by_cases adj : y = x+1
  · subst y; exact one x a
  have good : ∃ i, let u := x+3^a*i; let v := y+3^a*i
                    (u%2 = 0 ∧ v%2 = 0) ∨ (u%4 = 1 ∧ v%4 = 2) ∨ (u%4 = 2 ∧ v%4 = 1) := by
    obtain ⟨i,e⟩ := pick x a 0 (by decide)
    obtain ⟨j,f⟩ := pick x a 1 (by decide)
    obtain ⟨k,g⟩ := pick x a 2 (by decide)
    by_cases h : (y-x)%2 = 0
    · exact ⟨i,by dsimp; omega⟩
    by_cases r : (y-x)%4 = 1
    · exact ⟨j,by dsimp; omega⟩
    exact ⟨k,by dsimp; omega⟩
  obtain ⟨i,g⟩ := good
  obtain ⟨t,_,h,l,d⟩ := small _ _ (by omega : x+3^a*i+1 < y+3^a*i) g
  apply pull i t
  rw [h]
  exact parallel_le _ _ _ l
termination_by y-x
decreasing_by omega

theorem parallel (x y a : Nat) : Merge x y a a := by
  rcases Nat.le_total x y with h|h
  · exact parallel_le _ _ _ h
  · exact (parallel_le _ _ _ h).symm

theorem descend (H x y a b : Nat) (le : a ≤ b) (low : fuel H x y a b < duration H) :
    Merge x y a b := by
  by_cases eq : a = b
  · subst b; exact parallel ..
  have l : b-a < H := by
    by_cases h : H ≤ b-a
    · unfold fuel energy at low
      rw [Nat.sub_eq_zero_of_le h] at low
      simp [duration] at low; omega
    omega
  have d := drift H x y a b (by omega) l
  have choose : ∃ i, childFuel H (x+3^a*i) (y+3^b*i) a b < fuel H x y a b := by
    by_cases h : childFuel H x y a b < fuel H x y a b
    · exact ⟨0,by simpa using h⟩
    exact ⟨1,by simp only [Nat.mul_one]; omega⟩
  obtain ⟨i,s⟩ := choose
  apply pull i 1
  simp only [run,odds,Nat.add_zero]
  exact descend H _ _ _ _ (by omega) (Nat.lt_trans s low)
termination_by fuel H x y a b
decreasing_by exact s

theorem merge_le (x y a b : Nat) (le : a ≤ b) : Merge x y a b := by
  let H := b-a+1
  apply descend H _ _ _ _ le
  have t := extra H x y a b
  unfold energy at t
  rw [show H-(b-a) = 1 by unfold H; omega,Nat.one_pow,Nat.mul_sub,Nat.mul_one] at t
  have p : 0 < (4*H+1)*H^2 := Nat.mul_pos (by omega) (Nat.pow_pos (by unfold H; omega))
  have v := Nat.le_mul_of_pos_right (4*H+1) (show 0 < H^2 from Nat.pow_pos (by unfold H; omega))
  unfold duration
  omega

theorem merge (x y a b : Nat) : Merge x y a b := by
  rcases Nat.le_total a b with h|h
  · exact merge_le _ _ _ _ h
  · exact (merge_le _ _ _ _ h).symm

/-- Starting in any binary residue class, a finer class synchronizes
every member of a block at one time, with an affine common value. -/
theorem binary_block (r k n : Nat) :
    ∃ u l z a : Nat, ∀ j i : Nat, i ≤ n →
      run (r+2^k*(u+2^l*j)+i) (k+l) = z+3^a*j := by
  induction n with
  | zero =>
    refine ⟨0,0,run r k,odds r k,fun j i h => ?_⟩
    have : i = 0 := by omega
    simpa [this] using affine r j k
  | succ n ih =>
    obtain ⟨u,l,z,a,f⟩ := ih
    let w := r+2^k*u+(n+1)
    let t := k+l
    let b := odds w t
    have g (j : Nat) : run (r+2^k*(u+2^l*j)+(n+1)) t = run w t+3^b*j := by
      rw [Nat.mul_add,← Nat.mul_assoc (2^k),← Nat.pow_add,← Nat.add_assoc r,
        Nat.add_right_comm (r+2^k*u)]
      exact affine w j t
    obtain ⟨p,s,e,h⟩ := merge z (run w t) a b
    refine ⟨u+2^l*p,l+s,run (z+3^a*p) s,a+odds (z+3^a*p) s,fun j i hi => ?_⟩
    rw [show u+2^l*p+2^(l+s)*j = u+2^l*(p+2^s*j) by
      rw [Nat.pow_add,Nat.mul_assoc (2^l),Nat.mul_add,Nat.add_assoc],
      ← Nat.add_assoc k,run_add]
    have v (x c : Nat) :
        run (x+3^c*(p+2^s*j)) s = run (x+3^c*p) s+3^(c+odds (x+3^c*p) s)*j := by
      rw [Nat.mul_add,← Nat.add_assoc,Nat.mul_left_comm (3^c) (2^s),affine,
        ← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm _ c]
    by_cases q : i ≤ n
    · rw [f _ _ q,v]
    have iq : i = n+1 := by omega
    rw [iq,g,v,e,h]

open Progressions

theorem block (r d n : Nat) (hd : 0 < d) :
    ∃ u l t z c : Nat, 0 < c ∧ ∀ j i : Nat, i ≤ n →
      run (r+d*(u+2^l*j)+i) t = z+c*j := by
  obtain ⟨k,m,odd,rfl⟩ := strip d hd
  obtain ⟨u,l,z,a,f⟩ := binary_block r k n
  obtain ⟨s,p,h⟩ := period (2^l) m (Nat.pow_pos (by decide)) ((unit2 odd).symm.pow_left _)
  have e : EqMod (2^l) (m^s*u) u := by simpa using h.mul (EqMod.refl u)
  have v : 0 < m := by omega
  obtain ⟨q,hq⟩ := (EqMod.diff (Nat.le_mul_of_pos_left u (Nat.pow_pos v))).mp e
  have eq : m*(m^(s-1)*u) = u+2^l*q := by
    rw [← Nat.mul_assoc,← Nat.pow_succ',show (s-1).succ = s by omega]
    have := Nat.le_mul_of_pos_left u (Nat.pow_pos v (n:=s))
    omega
  refine ⟨m^(s-1)*u,l,k+l,z+3^a*q,3^a*m,Nat.mul_pos (Nat.pow_pos (by decide)) v,
    fun j i hi => ?_⟩
  rw [Nat.mul_assoc (2^k),Nat.mul_add m,eq,Nat.mul_left_comm m (2^l),
    Nat.add_assoc u,← Nat.mul_add,f _ _ hi,Nat.mul_add,Nat.add_assoc, Nat.mul_assoc]


open Forest

/-- Count starting positions of blocks whose members all hit m at
the same time. That time may vary from one block to the next. -/
theorem block_count (r d n m : Nat) (hd : 0 < d) (hm : m%3 ≠ 0) :
    ∃ C : Nat, 0 < C ∧ ∀ s : Nat, ∃ xs : List Nat, s^3 ≤ xs.length ∧ xs.Nodup ∧
      ∀ x ∈ xs, 0 < x ∧ x ≤ C*s^4 ∧ (∃ j, x = r+d*j) ∧
        ∃ v, ∀ i ≤ n, run (x+i) v = m := by
  classical
  obtain ⟨u,l,t,z,c,hc,f⟩ := block (r+d) d n hd
  obtain ⟨A,p,g⟩ := progression_count z c m hc hm
  let C := 2^t*A
  refine ⟨C,Nat.mul_pos (Nat.pow_pos (by decide)) p,fun s => ?_⟩
  obtain ⟨ys,b,nd,w⟩ := g s
  let valid := fun x => 0 < x ∧ (∃ j, x = r+d*j) ∧ ∃ v, ∀ i ≤ n, run (x+i) v = m
  let xs := (List.range (C*s^4+1)).filter (fun x => decide (valid x))
  have sub : ys ⊆ xs.map (fun x => run x t) := by
    intro y hy
    obtain ⟨_,bound,⟨j,e⟩,v,h⟩ := w y hy
    let x := r+d+d*(u+2^l*j)
    have eq (i : Nat) (hi : i ≤ n) : run (x+i) t = y := (f j i hi).trans e.symm
    have base : run x t = y := eq 0 (Nat.zero_le _)
    have lim := input_bound x t
    rw [base] at lim
    have size : x ≤ C*s^4 := by
      unfold C
      rw [Nat.mul_assoc]
      exact Nat.le_trans lim (Nat.mul_le_mul_left _ bound)
    have ok : valid x := by
      refine ⟨by unfold x; omega,⟨u+2^l*j+1,by unfold x; rw [Nat.mul_succ]; omega⟩,
        t+v,fun i hi => ?_⟩
      rw [run_add,eq i hi,h]
    exact List.mem_map.mpr ⟨x,List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),decide_eq_true ok⟩,base⟩
  have num := Nat.le_trans b (nd.length_le_of_subset sub)
  rw [List.length_map] at num
  refine ⟨xs,num,List.filter_sublist.nodup List.nodup_range,fun x hx => ?_⟩
  obtain ⟨a,h⟩ := List.mem_filter.mp hx
  obtain ⟨v,q⟩ := of_decide_eq_true h
  exact ⟨v,Nat.le_of_lt_succ (List.mem_range.mp a),q⟩

theorem bad_blocks (bad : ¬ Conjecture) (r d n : Nat) (hd : 0 < d) :
    ∃ C : Nat, 0 < C ∧ ∀ s : Nat, ∃ xs : List Nat, s^3 ≤ xs.length ∧ xs.Nodup ∧
      ∀ x ∈ xs, 0 < x ∧ x ≤ C*s^4 ∧ (∃ j, x = r+d*j) ∧
        ∀ i ≤ n, ¬ ReachesOne (x+i) := by
  obtain ⟨j,_,no⟩ := (mixed bad 1 3 0 (by decide)).2
  obtain ⟨C,c,h⟩ := block_count r d n (1+3*j) hd (by omega)
  refine ⟨C,c,fun s => ?_⟩
  obtain ⟨xs,l,nd,f⟩ := h s
  refine ⟨xs,l,nd,fun x hx => ?_⟩
  obtain ⟨p,b,e,t,g⟩ := f x hx
  exact ⟨p,b,e,fun i hi win => no (g i hi ▸ forward _ t win)⟩

theorem bounded_gaps_iff : Conjecture ↔
    ∃ r d n : Nat, 0 < d ∧ ∀ j : Nat, 0 < r+d*j → ∃ i ≤ n, ReachesOne (r+d*j+i) := by
  constructor
  · intro yes
    exact ⟨1,1,0,by decide,fun j p => ⟨0,Nat.le_refl _,yes _ p⟩⟩
  · rintro ⟨r,d,n,hd,g⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨C,_,f⟩ := bad_blocks bad r d n hd
    obtain ⟨xs,l,_,w⟩ := f 1
    have ne : xs ≠ [] := by intro e; simp [e] at l
    obtain ⟨p,_,⟨j,e⟩,no⟩ := w _ (List.head_mem ne)
    rw [e] at p no
    obtain ⟨i,h,win⟩ := g j p
    exact no i h win

end Collatz.Translate
