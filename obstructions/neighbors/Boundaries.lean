import obstructions.ancestors.Routes

/-!
Color n according to whether its orbit reaches 1. Few changes between
adjacent colors imply that most cells keep their color under both binary
and ternary subdivision. The ability to align two such cells contradicts
the lower bounds on both colors in a window.
-/
namespace Collatz.Boundaries
open Windows

open Classical in
noncomputable def color (n : Nat) := decide (ReachesOne n)

def diff (a b : Bool) : Nat := if a = b then 0 else 1

noncomputable def edge (i : Nat) := diff (color i) (color (i+1))
noncomputable def changes (N : Nat) := total edge 0 N

theorem tri (a b c : Bool) : diff a c ≤ diff a b + diff b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem step_color (n : Nat) : color (step n) = color n := by
  have e : ReachesOne (step n) ↔ ReachesOne n :=
    ⟨ReachesOne.back,fun h => Progressions.forward n 1 h⟩
  simp [color,e]

theorem even (n : Nat) : color (2*n) = color n := by
  rw [← step_color (2*n),show step (2*n) = n by unfold step; split <;> omega]

theorem odd (n : Nat) : color (2*n+1) = color (3*n+2) := by
  rw [← step_color (2*n+1),show step (2*n+1) = 3*n+2 by unfold step; split <;> omega]

theorem sum_mono {f g : Nat → Nat} (a l : Nat) (h : ∀ i, f i ≤ g i) :
    total f a l ≤ total g a l := by
  induction l with
  | zero => exact Nat.le_refl _
  | succ l ih => exact Nat.add_le_add ih (h _)

theorem sum_plus (f g : Nat → Nat) (a l : Nat) :
    total (fun i => f i + g i) a l = total f a l + total g a l := by
  induction l with
  | zero => rfl
  | succ l ih => simp only [total,ih]; omega

theorem sum_scale (f : Nat → Nat) (a l c : Nat) :
    total (fun i => c*f i) a l = c * total f a l := by
  induction l with
  | zero => simp [total]
  | succ l ih => simp only [total,ih,Nat.left_distrib]

theorem sum_constant (a l c : Nat) : total (fun _ => c) a l = l*c := by
  induction l with
  | zero => simp [total]
  | succ l ih => rw [total,ih,Nat.succ_mul]

theorem sum_blocks (f : Nat → Nat) (b n : Nat) :
    total (fun x => total f (b*x) b) 0 n = total f 0 (b*n) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,ih,Nat.mul_succ,split_total,Nat.zero_add,Nat.zero_add]

noncomputable def mismatch (c : Bool) (x : Nat) := diff c (color x)

noncomputable def err (b n : Nat) := total (mismatch (color n)) (b*n) b

theorem local_errors (n : Nat) :
    err 2 n ≤ total edge (2*n) 2 ∧
    err 3 n ≤ 3 * (total edge (2*n) 2 + total edge (3*n) 3) := by
  have a := tri (color n) (color (3*n+2)) (color (3*n+1))
  have b := tri (color n) (color (3*n+1)) (color (3*n))
  have symm (u v : Bool) : diff u v = diff v u := by cases u <;> cases v <;> decide
  rw [symm (color (3*n+2))] at a
  rw [symm (color (3*n+1))] at b
  simp only [err,total,edge,mismatch,Nat.add_zero,Nat.zero_add,even,odd,
    show 3*n+1+1 = 3*n+2 by omega,show ∀ v, diff v v = 0 by simp [diff]]
  omega

theorem error_sum (b n : Nat) (base : b = 2 ∨ b = 3) :
    total (err b) 0 n ≤ 6*changes (3*n) := by
  have h := split_total edge 0 (2*n) n
  rw [show 2*n+n = 3*n by omega] at h
  unfold changes
  rcases base with rfl|rfl
  · have a := sum_mono 0 n (fun i => (local_errors i).1)
    rw [sum_blocks] at a
    omega
  · have a := sum_mono 0 n (fun i => (local_errors i).2)
    rw [sum_scale,sum_plus,sum_blocks,sum_blocks] at a
    omega

-- The cost counts discrepancies at all subdivision depths with
-- multiplicity. Normalizing by b^t makes the cost nondecreasing in t.
noncomputable def cost (b : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, x => total (cost b t) (b*x) b + b^t*err b x

noncomputable def mistakes (b t x : Nat) :=
  total (mismatch (color x)) (b^t*x) (b^t)

theorem mistake_bound (b t x : Nat) : mistakes b t x ≤ cost b t x := by
  induction t generalizing x with
  | zero => simp [mistakes,mismatch,diff,total,cost]
  | succ t ih =>
    have aux (n : Nat) : total (mismatch (color x)) (b^t*(b*x)) (b^t*n) ≤
        total (cost b t) (b*x) n + b^t * total (mismatch (color x)) (b*x) n := by
      induction n with
      | zero => simp [total]
      | succ n i =>
        let y := b*x+n
        have h := sum_mono (b^t*y) (b^t) (f := mismatch (color x))
          (g := fun j => mismatch (color x) y + mismatch (color y) j)
          (fun j => tri _ _ _)
        rw [sum_plus,sum_constant] at h
        have a := Nat.le_trans h (Nat.add_le_add_left (ih y) _)
        unfold y at a
        rw [Nat.mul_succ,split_total,← Nat.left_distrib]
        rw [total, total.eq_2 (mismatch (color x)) (b*x) n, Nat.left_distrib (b^t) (total _ _ _)]
        omega
    unfold mistakes
    rw [Nat.pow_succ,Nat.mul_assoc,cost]
    exact aux b

theorem cost_mono (b t x : Nat) : b*cost b t x ≤ cost b (t+1) x := by
  induction t generalizing x with
  | zero => simp [cost]
  | succ t ih =>
    have h := sum_mono (b*x) b ih
    rw [sum_scale] at h
    simp only [cost]
    rw [Nat.left_distrib,← Nat.mul_assoc b,Nat.mul_comm b (b^t),← Nat.pow_succ]
    exact Nat.add_le_add_right h _

theorem cost_sum (b t N : Nat) :
    total (cost b (t+1)) 0 N =
      total (cost b t) 0 (b*N) + b^t * total (err b) 0 N := by
  have e : cost b (t+1) = fun x =>
      total (cost b t) (b*x) b + b^t*err b x := by funext x; rw [cost]
  rw [e,sum_plus,sum_scale,sum_blocks]

-- A geometric series with common ratio 7/8 bounds the accumulated
-- error, since b^3 ≤ (7b/8)^4 for b = 2 or 3.
theorem cost_bound (b : Nat) (base : b = 2 ∨ b = 3) (K : Nat) (hk : 0 < K)
    (t N u v : Nat) (budget : (3*N)^3*v^4 ≤ u^4*K)
    (rare : ∀ M ≥ N, (changes (3*M))^4*K ≤ (3*M)^3) :
    total (cost b t) 0 N * v ≤ 48*u*b^t := by
  induction t generalizing N u v with
  | zero =>
    have e : cost b 0 = fun _ => 0 := by funext x; rfl
    simp [e,sum_constant]
  | succ t ih =>
    have l : N ≤ b*N := Nat.le_mul_of_pos_left N (by omega)
    have quota : (3*(b*N))^3*(8*v)^4 ≤ (7*b*u)^4*K := by
      have h : b^3 * 8^4 ≤ (7*b)^4 := by rcases base with rfl|rfl <;> decide
      have r := Nat.mul_le_mul budget h
      rw [Nat.mul_left_comm 3 b,Nat.mul_pow b,Nat.mul_pow 8,Nat.mul_pow (7*b)]
      simp only [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] at r ⊢
      exact r
    have d := ih _ _ _ quota (fun M m => rare M (Nat.le_trans l m))
    have cap : changes (3*N)*v ≤ u := by
      apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
      apply Nat.le_of_mul_le_mul_right _ hk
      rw [Nat.mul_pow,Nat.mul_right_comm]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (rare N (Nat.le_refl _))) budget
    have h := Nat.le_trans (Nat.mul_le_mul_right v (error_sum b N base))
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 6 cap)
    have a := Nat.mul_le_mul_left (b^t) h
    have aux (x y z : Nat) (p : x*8 ≤ 48*7*z) (q : y ≤ 6*z) :
        x+y ≤ 48*z := by omega
    rw [cost_sum,Nat.right_distrib,Nat.pow_succ]
    have r := Nat.le_mul_of_pos_left (6*u*b^t) (show 0 < b by omega)
    calc
      _ ≤ 48*(b*u*b^t) := by
        apply aux
        · apply Nat.le_trans (Nat.le_of_eq (by ac_rfl : _ = total (cost b t) 0 (b*N)*(8*v)))
          exact Nat.le_trans d (Nat.le_of_eq (by ac_rfl))
        · rw [Nat.mul_assoc (b^t)]
          exact Nat.le_trans a (by
            rw [Nat.mul_comm (b^t)]
            exact Nat.le_trans r (Nat.le_of_eq (by ac_rfl)))
      _ = _ := by ac_rfl

theorem low_cost {b t x : Nat} (_hb : 0 < b) (c : 8*cost b t x < b^t)
    (i : Nat) (l : i ≤ t) : 8*mistakes b i x < b^i := by
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 8 (mistake_bound b i x))
  induction t with
  | zero =>
    have e : i = 0 := by omega
    subst i; exact c
  | succ t ih =>
    by_cases h : i = t+1
    · subst i; exact c
    apply ih _ (by omega)
    apply Nat.lt_of_mul_lt_mul_left (a := b)
    rw [Nat.mul_left_comm b 8,Nat.mul_comm b (b^t),← Nat.pow_succ]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (cost_mono b t x)) c

theorem clean (b t N s : Nat) (xs : List Nat) (nd : xs.Nodup) (len : s^3 ≤ xs.length)
    (lt : ∀ x ∈ xs, x < N)
    (small : total (cost b t) 0 N * 512 ≤ 48*s^3*b^t)
    (hs : 0 < s) (hb : 0 < b) :
    ∃ x ∈ xs, ∀ i ≤ t, 8*mistakes b i x < b^i := by
  have some : ∃ x ∈ xs, 8*cost b t x < b^t := by
    apply Classical.byContradiction
    intro no
    have low (ys : List Nat) (sub : ys ⊆ xs) :
        ys.length*b^t ≤ 8*(ys.map (cost b t)).sum := by
      induction ys with
      | nil => simp
      | cons y ys ih =>
        have a := ih (fun _ m => sub (by simp [m]))
        have d : b^t ≤ 8*cost b t y :=
          Nat.le_of_not_gt (fun h => no ⟨y,sub (by simp),h⟩)
        rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]; omega
    have l := Nat.le_trans (Nat.mul_le_mul_right (b^t) len)
      (Nat.le_trans (low xs (fun _ h => h)) (Nat.mul_le_mul_left 8
        (sum_total xs _ N nd lt)))
    have p : 0 < s^3*b^t := Nat.mul_pos (Nat.pow_pos hs) (Nat.pow_pos hb)
    rw [Nat.mul_assoc 48] at small
    omega
  obtain ⟨x,hx,c⟩ := some
  exact ⟨x,hx,low_cost hb c⟩

theorem overlap {P Q x y : Nat} (a : Q*y ≤ P*x) (l : 4*(P*x) ≤ 4*(Q*y)+Q)
    (p : Q ≤ P) (r : P ≤ 3*Q) (ne : color x ≠ color y)
    (c : 8*total (mismatch (color x)) (P*x) P < P)
    (d : 8*total (mismatch (color y)) (Q*y) Q < Q) : False := by
  let L := P*x-Q*y
  let W := Q-L
  have h : L ≤ Q := by unfold L; omega
  have f : total (mismatch (color x)) (P*x) W ≤ total (mismatch (color x)) (P*x) P := by
    have := split_total (mismatch (color x)) (P*x) W (P-W)
    rw [Nat.add_sub_of_le (by unfold W; omega : W ≤ P)] at this
    omega
  have e := split_total (mismatch (color y)) (Q*y) L W
  rw [show L+W = Q by unfold W; omega,show Q*y+L = P*x by unfold L; omega] at e
  have eq (z : Nat) : mismatch (color x) z + mismatch (color y) z = 1 := by
    unfold mismatch
    revert ne
    cases color x <;> cases color y <;> cases color z <;> decide
  have w := sum_plus (mismatch (color x)) (mismatch (color y)) (P*x) W
  simp only [eq,sum_constant,Nat.mul_one] at w
  unfold W L at *
  omega

theorem align (N : Nat) (hn : 0 < N) :
    ∃ T, ∀ x y, 0 < x → x ≤ y → y ≤ 2*x → y < N →
      ∃ i ≤ T, ∃ j ≤ T, 3^j*y ≤ 2^i*x ∧ 4*(2^i*x) ≤ 4*(3^j*y)+3^j ∧
        3^j ≤ 2^i ∧ 2^i ≤ 3*3^j := by
  obtain ⟨e,j,lt,h⟩ := ratio (4*N)
  refine ⟨(e+j)*3^j,fun x y hx l u v => ?_⟩
  have p := Nat.pow_pos (by decide : 0 < 3) (n:=j)
  obtain ⟨k,q,a,b⟩ := crossing _ _ _ _ p lt l u
  have d : 4*N*((2^e)^k*x) ≤ (4*N+1)*((3^j)^k*y) := by
    apply Nat.le_of_mul_le_mul_right _ p
    have r := Nat.mul_le_mul_left (4*N) b
    have s := Nat.mul_le_mul_left ((3^j)^k*y) h
    unfold Close at s
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at r s ⊢
    exact Nat.le_trans r s
  have f : 4*((2^e)^k*x) ≤ 4*((3^j)^k*y)+(3^j)^k := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [Nat.succ_mul (4*N),Nat.mul_right_comm 4 N,Nat.mul_right_comm 4 N] at d
    rw [Nat.right_distrib]
    exact Nat.le_trans d (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_of_lt v)) _)
  have w : (3^j)^k ≤ (2^e)^k := Nat.pow_le_pow_left (Nat.le_of_lt lt) k
  have g : (2^e)^k ≤ 3*(3^j)^k := by
    apply Nat.le_of_mul_le_mul_right _ hx
    have b := Nat.mul_le_mul_left ((3^j)^k) u
    rw [Nat.mul_left_comm] at b
    have z := Nat.le_mul_of_pos_right ((3^j)^k) hx
    rw [Nat.mul_assoc]
    omega
  refine ⟨e*k,Nat.mul_le_mul (by omega) q,j*k,Nat.mul_le_mul (by omega) q,?_⟩
  rw [Nat.pow_mul,Nat.pow_mul]
  exact ⟨a,f,w,g⟩

-- If Collatz fails, infinitely often the number of neighboring starts
-- with different outcomes is at least a constant times N^(3/4).
theorem many_changes (bad : ¬ Conjecture) :
    ∃ K : Nat, 0 < K ∧ ∀ B : Nat, ∃ n ≥ B, n^3 ≤ (changes n)^4*K := by
  obtain ⟨C,c,f⟩ := Routes.two_basins bad 0 1 3 (by decide) (by decide)
  let K := (3*(6*C))^3*512^4
  have hk : 0 < K := Nat.mul_pos
    (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) c))) (by decide)
  refine ⟨K,hk,fun B => ?_⟩
  apply Classical.byContradiction
  intro no
  let s := B+1
  let D := C*s^4
  let N := 6*D
  have hs : 0 < s := by unfold s; omega
  have dl : s ≤ D := Nat.le_trans (by simpa using Nat.pow_le_pow_right hs (by decide : 1 ≤ 4))
    (Nat.le_mul_of_pos_left _ c)
  have hn : 0 < N := by unfold N; omega
  have rare (M : Nat) (l : M ≥ N) : (changes (3*M))^4*K ≤ (3*M)^3 := by
    exact Nat.le_of_not_gt (fun h => no ⟨3*M,by unfold N at l; unfold s at dl; omega,
      Nat.le_of_lt h⟩)
  have budget : (3*N)^3*512^4 ≤ (s^3)^4*K := by
    unfold K N D
    rw [← Nat.mul_assoc 6,← Nat.mul_assoc 3,Nat.mul_pow,← Nat.pow_mul s 4 3,
      ← Nat.pow_mul s 3 4,Nat.mul_comm 4 3]
    exact Nat.le_of_eq (by ac_rfl)
  obtain ⟨T,scale⟩ := align N hn
  obtain ⟨xs,lx,nx,px⟩ := f s (3*D) hs (by unfold D; omega) True
  obtain ⟨ys,ly,ny,py⟩ := f s (4*D) hs (by unfold D; omega) False
  obtain ⟨x,hx,ax⟩ := clean 2 T N s xs nx lx (by
    intro x h
    obtain ⟨⟨_,u⟩,_⟩ := px x h
    unfold N; omega) (cost_bound 2 (.inl rfl) K hk T _ _ _ budget rare) hs (by decide)
  obtain ⟨y,hy,ay⟩ := clean 3 T N s ys ny ly (by
    intro y h
    obtain ⟨⟨_,u⟩,_⟩ := py y h
    unfold N; omega) (cost_bound 3 (.inr rfl) K hk T _ _ _ budget rare) hs (by decide)
  obtain ⟨⟨p,q⟩,_,cx⟩ := px x hx
  obtain ⟨⟨r,w⟩,_,cy⟩ := py y hy
  obtain ⟨i,hi,j,hj,l,u,v,g⟩ := scale x y (by omega) (by omega) (by omega)
    (by unfold N; omega)
  exact overlap l u v g (by simp [color,cx,cy]) (ax i hi) (ay j hj)

-- Only an isolated middle color adds changes under binary refinement.
noncomputable def island (i : Nat) :=
  if color (2*i+1) != color (2*i) && color (2*i+1) != color (2*i+2) then 1 else 0

noncomputable def islands (N : Nat) := total island 0 N

theorem refinement (N : Nat) : changes (2*N) = changes N + 2*islands N := by
  have local_step (i : Nat) : total edge (2*i) 2 = edge i + 2*island i := by
    simp only [total,Nat.add_zero,Nat.zero_add,edge,island,even,
      show 2*i+1+1 = 2*i+2 by omega,show 2*i+2 = 2*(i+1) by omega]
    cases color i <;> cases color (i+1) <;> cases color (2*i+1) <;> decide
  unfold changes islands
  rw [← sum_blocks,← sum_scale,← sum_plus]
  simp only [local_step]

theorem quartic (x y : Nat) : (x+2*y)^4 ≤ 2*x^4 + 104976*y^4 := by
  by_cases h : 16*y ≤ x
  · have l := Nat.pow_le_pow_left (show 8*(x+2*y) ≤ 9*x by omega) 4
    rw [Nat.mul_pow,Nat.mul_pow 9] at l
    omega
  · have l := Nat.pow_le_pow_left (show x+2*y ≤ 18*y by omega) 4
    rw [Nat.mul_pow 18] at l
    omega

theorem propagate (K B : Nat)
    (small : ∀ i ≥ B, (islands (2^i))^4*(104976*K) ≤ (2^i)^3) :
    ∃ C : Nat, ∀ i ≥ B, (changes (2^i))^4*K ≤ C*2^i + (2^i)^3 := by
  let C := (changes (2^B))^4*K
  refine ⟨C,fun i hi => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  induction j with
  | zero =>
    exact Nat.le_trans (Nat.le_mul_of_pos_right C (Nat.pow_pos (by decide)))
      (Nat.le_add_right ..)
  | succ j ih =>
    specialize ih (by omega)
    rw [← Nat.add_assoc,Nat.pow_succ 2 (B+j),Nat.mul_comm _ 2,refinement]
    have h := Nat.mul_le_mul_right K (quartic (changes (2^(B+j))) (islands (2^(B+j))))
    rw [Nat.right_distrib,Nat.mul_assoc 2,Nat.mul_comm 104976,Nat.mul_assoc _ 104976] at h
    have := small (B+j) (by omega)
    rw [Nat.mul_left_comm C 2,Nat.mul_pow 2]
    omega

theorem frequent_islands (bad : ¬ Conjecture) :
    ∃ K : Nat, 0 < K ∧ ∀ B, ∃ i ≥ B, (2^i)^3 ≤ (islands (2^i))^4*K := by
  obtain ⟨k,hk,h⟩ := many_changes bad
  let K := k*17
  refine ⟨104976*K,by unfold K; omega,fun B => ?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨C,g⟩ := propagate K B (fun i l =>
    Nat.le_of_not_gt (fun z => no ⟨i,l,Nat.le_of_lt z⟩))
  obtain ⟨n,l,a⟩ := h (C+2^B+1)
  have hb : 0 < 2^B := Nat.pow_pos (by decide)
  have hn : n ≠ 0 := by omega
  let i := n.log2+1
  have up : n < 2^i := Nat.lt_log2_self
  have down : 2^i ≤ 2*n := by
    unfold i
    rw [Nat.pow_succ]
    have := Nat.log2_self_le hn
    omega
  have bi := (Nat.le_log2 hn).mpr (show 2^B ≤ n by omega)
  have c := g i (by unfold i; omega)
  have e : changes n ≤ changes (2^i) := by
    have s := split_total edge 0 n (2^i-n)
    rw [Nat.add_sub_of_le (Nat.le_of_lt up)] at s
    unfold changes; omega
  have f := Nat.le_trans a (Nat.mul_le_mul_right k (Nat.pow_le_pow_left e 4))
  have p := Nat.pow_le_pow_left down 3
  have self : 2^i ≤ (2^i)^2 := by
    simpa using Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2) (n:=i)) (by decide : 1 ≤ 2)
  have q := Nat.mul_le_mul_right (2^i) (show C ≤ (2^i)^2 by omega)
  rw [Nat.mul_pow 2] at p
  unfold K at c
  rw [← Nat.mul_assoc] at c
  rw [← Nat.pow_succ (2^i) 2] at q
  change C*2^i ≤ (2^i)^3 at q
  have z : 0 < n^3 := Nat.pow_pos (by omega)
  omega

-- A finite test compares the odd start to its two neighbors. Either
-- trajectory may take more steps to get to the meeting point.
def joins (x y T : Nat) : Bool :=
  (List.range (T+1)).any fun t =>
    (List.range (T+1)).any fun u => run x t == run y u

def separated (i T : Nat) : Nat :=
  if joins (2*i+1) (2*i) T || joins (2*i+1) (2*i+2) T then 0 else 1

def score (N T : Nat) := total (fun i => separated i T) 1 N

theorem join_color {x y T : Nat} (h : joins x y T = true) : color x = color y := by
  simp only [joins,List.any_eq_true,beq_iff_eq] at h
  obtain ⟨t,_,u,_,e⟩ := h
  have p : ReachesOne x ↔ ReachesOne y := by
    constructor
    · intro a
      exact rewind y u (e ▸ Progressions.forward x t a)
    · intro a
      exact rewind x t (e.symm ▸ Progressions.forward y u a)
  simp [color,p]

theorem island_bound (N T : Nat) : islands N ≤ 1 + score N T := by
  have l (i : Nat) : island i ≤ separated i T := by
    unfold separated
    split
    · rename_i h
      rcases Bool.or_eq_true_iff.mp h with e|e
      · simp [island,join_color e]
      · simp [island,join_color e]
    · unfold island; split <;> omega
  have g := sum_mono 1 N l
  have w := split_total island 0 1 N
  rw [Nat.add_comm 1] at w
  simp only [total,Nat.zero_add] at w
  have a : island 0 ≤ 1 := by unfold island; split <;> omega
  unfold score islands
  omega

theorem zero_score (yes : Conjecture) (i : Nat) : ∃ T, score (2^i) T = 0 := by
  obtain ⟨T,f⟩ := Forest.clears yes (2*(2^i+1)+2)
  have meet (j : Nat) (lo : 1 ≤ j) (hi : j ≤ 2^i+1) : separated j T = 0 := by
    obtain ⟨t,lt,e⟩ := Routes.within_run _ _ (f T (Nat.le_refl _) (2*j+1) (by omega) (by omega))
    obtain ⟨u,lu,h⟩ := Routes.within_run _ _ (f T (Nat.le_refl _) (2*j) (by omega) (by omega))
    have c : joins (2*j+1) (2*j) T = true := by
      simp only [joins,List.any_eq_true,List.mem_range,beq_iff_eq]
      exact ⟨t,by omega,u,by omega,e.trans h.symm⟩
    simp [separated,c]
  have zero (n : Nat) (le : n ≤ 2^i) : score n T = 0 := by
    unfold score
    induction n with
    | zero => rfl
    | succ n ih => rw [total,ih (by omega),meet _ (by omega) (by omega)]
  exact ⟨T,zero _ (Nat.le_refl _)⟩

/-- It suffices that, at each sufficiently large dyadic scale, nearly
    all odd starts meet either neighbor. The time bound may vary with
    the scale, and meeting does not have to take place at 1. -/
theorem neighbors_iff : Conjecture ↔
    ∀ K : Nat, ∃ B, ∀ i ≥ B, ∃ T, (1+score (2^i) T)^4*K < (2^i)^3 := by
  constructor
  · intro yes K
    refine ⟨K,fun i l => ?_⟩
    obtain ⟨T,zero⟩ := zero_score yes i
    have h : K < 2^i := Nat.lt_of_le_of_lt l Nat.lt_two_pow_self
    refine ⟨T,?_⟩
    rw [zero]
    have q : 2^i ≤ (2^i)^3 := by
      simpa using Nat.pow_le_pow_right (Nat.pow_pos (by decide : 0 < 2) (n:=i)) (by decide : 1 ≤ 3)
    simpa using Nat.lt_of_lt_of_le h q
  · intro tests
    apply Classical.byContradiction
    intro bad
    obtain ⟨K,_,f⟩ := frequent_islands bad
    obtain ⟨B,h⟩ := tests K
    obtain ⟨i,l,w⟩ := f B
    obtain ⟨T,e⟩ := h i l
    exact Nat.not_lt_of_ge (Nat.le_trans w
      (Nat.mul_le_mul_right K (Nat.pow_le_pow_left (island_bound _ T) 4))) e

end Collatz.Boundaries
