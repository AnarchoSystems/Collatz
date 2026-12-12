import obstructions.neighbors.Horizon

/-!
For two affine families with unequal slopes, bound the fraction of lifts
where the odd-step counts never balance. This controls the first return
of the count difference to zero. Equality of values needs a separate argument.
-/
namespace Collatz.Return
open Progressions Boundaries

def delay (x y : Nat) : Nat → Nat
  | 0 => 0
  | l+1 => if x % 2^(l+1) = y % 2^(l+1) then l+1 else delay x y l

theorem spec (x y l : Nat) : delay x y l ≤ l ∧ EqMod (2^(delay x y l)) x y := by
  induction l with
  | zero => simp [delay,EqMod,Nat.mod_one]
  | succ l ih =>
    rw [delay]
    split
    · exact ⟨Nat.le_refl _,by assumption⟩
    · exact ⟨by omega,ih.2⟩

theorem maximal {x y r l : Nat} (h : EqMod (2^r) x y) (le : r ≤ l) :
    r ≤ delay x y l := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [delay]
    split
    · omega
    · rename_i e
      apply ih
      by_cases a : r = l+1
      · subst r; contradiction
      omega

theorem back {x y r : Nat} (p : x%2 = y%2) (h : EqMod (2^r) (step x) (step y)) :
    EqMod (2^(r+1)) x y := by
  have e : EqMod (2^(r+1)) (2*step x) (2*step y) := by
    obtain ⟨a,b,t⟩ := Nat.mod_eq_mod_iff.mp h
    apply Nat.mod_eq_mod_iff.mpr
    exact ⟨a,b,by rw [Nat.pow_succ,← Nat.mul_assoc,← Nat.mul_assoc b]; omega⟩
  by_cases u : x%2 = 0
  · rw [show 2*step x = x by unfold step; split <;> omega,
        show 2*step y = y by unfold step; split <;> omega] at e
    exact e
  rw [odd_step _ (by omega),odd_step _ (by omega)] at e
  exact e.cancelAdd.cancelMul ((show Nat.Coprime 2 3 by decide).pow_left _)

theorem shift (x a : Nat) : (x+3^a)%2 = 1-x%2 := by
  have := odd_pow a
  omega

theorem clash {x y a b r : Nat} (h : EqMod (2^r) x y)
    (g : EqMod (2^r) (x+3^a) (y+3^b)) (ab : a < b) (l : 2*(b-a) ≤ r) : False := by
  have w := (g.trans (h.symm.add (EqMod.refl (3^b))))
  rw [Nat.add_comm x,Nat.add_comm x] at w
  have z := w.cancelAdd
  rw [show 3^b = 3^a*3^(b-a) by rw [← Nat.pow_add,Nat.add_sub_of_le (by omega)],
    ← Nat.mul_one (3^a)] at z
  simp only [Nat.mul_one] at z
  have v : EqMod (2^r) (3^a*1) (3^a*3^(b-a)) := by simpa using z
  have e := v.cancelMul (((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _)
  have f : 1 < 3^(b-a) := Nat.one_lt_pow (by omega) (by decide)
  have q : 3^(b-a) < 2^r := by
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) l)
    rw [Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  unfold EqMod at e
  rw [Nat.mod_eq_of_lt q,Nat.mod_eq_of_lt (by omega : 1 < 2^r)] at e
  omega


def cap (H d : Nat) := delay 1 (3^d) (2*H)

theorem tick {x y a b H : Nat} (ab : a < b) (l : b-a ≤ H) (p : x%2 = y%2) :
    let L := cap H (b-a)
    delay (step x) (step y) L + delay (step (x+3^a)) (step (y+3^b)) L + 1 ≤
      2*delay x y L := by
  intro L
  let i := delay (step x) (step y) L
  let j := delay (step (x+3^a)) (step (y+3^b)) L
  have hi : i ≤ L := (spec ..).1
  have hj : j ≤ L := (spec ..).1
  have u : EqMod (2^(i+1)) x y := back p (spec ..).2
  have v : EqMod (2^(j+1)) (x+3^a) (y+3^b) :=
    back (by rw [shift,shift,p]) (spec ..).2
  have c : EqMod (2^L) (3^a) (3^b) := by
    have e : EqMod (2^L) 1 (3^(b-a)) := (spec ..).2
    have z := (EqMod.refl (3^a)).mul e
    rw [Nat.mul_one,← Nat.pow_add,Nat.add_sub_of_le (by omega)] at z
    exact z
  have t : min (i+1) L ≤ delay x y L :=
    maximal (u.weaken (Nat.pow_dvd_pow _ (Nat.min_le_left ..))) (Nat.min_le_right ..)
  have s : min (j+1) L ≤ delay x y L := by
    have w := v.weaken (Nat.pow_dvd_pow _ (Nat.min_le_left (j+1) L))
    have z := c.weaken (Nat.pow_dvd_pow _ (Nat.min_le_right (j+1) L))
    exact maximal (w.trans ((EqMod.refl y).add z.symm)).cancelAdd (Nat.min_le_right ..)
  change i+j+1 ≤ 2*delay x y L
  by_cases f : i = L ∧ j = L
  · rw [f.1] at u
    rw [f.2] at v
    by_cases g : 2*(b-a) ≤ L+1
    · exact (clash u v ab g).elim
    have w := v.trans (u.symm.add (EqMod.refl (3^b)))
    rw [Nat.add_comm x,Nat.add_comm x] at w
    have z : EqMod (2^(L+1)) (3^a*1) (3^a*3^(b-a)) := by
      rw [Nat.mul_one,← Nat.pow_add,Nat.add_sub_of_le (by omega)]
      exact w.cancelAdd
    have r := z.cancelMul (((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _)
    have bad : L+1 ≤ L := maximal r (by omega : L+1 ≤ 2*H)
    omega
  omega

def energy (H d : Nat) := (4*H+1)*(H^2-(H-d)^2)

theorem bend (H d : Nat) (a : 0 < d) (b : d < H) :
    energy H (d+1) + energy H (d-1) + 2*(4*H+1) = 2*energy H d := by
  let k := H-(d+1)
  have f : H-d = k+1 := by unfold k; omega
  have g : H-(d-1) = k+1+1 := by unfold k; omega
  have w := Nat.pow_le_pow_left (show k+1+1 ≤ H by omega) 2
  have z : k^2 + (k+1+1)^2 = 2*(k+1)^2+2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]; omega
  have s := Nat.pow_le_pow_left (show k+1 ≤ H by omega) 2
  have t := Nat.pow_le_pow_left (show k ≤ H by omega) 2
  unfold energy
  rw [g,f,Nat.mul_comm 2 (4*H+1),← Nat.mul_add,← Nat.mul_add,Nat.mul_left_comm 2]
  exact congrArg ((4*H+1)*·) (by change H^2-k^2 + _ + _ = _; omega)

def fuel (H x y a b : Nat) :=
  energy H (b-a) + 2*delay x y (cap H (b-a))

theorem extra (H x y a b : Nat) : fuel H x y a b ≤ energy H (b-a) + 4*H := by
  have h := (spec x y (cap H (b-a))).1
  have l : cap H (b-a) ≤ 2*H := (spec ..).1
  unfold fuel; omega

def childFuel (H x y a b : Nat) :=
  fuel H (step x) (step y) (a+x%2) (b+y%2)

theorem drift (H x y a b : Nat) (ab : a < b) (l : b-a < H) :
    childFuel H x y a b + childFuel H (x+3^a) (y+3^b) a b + 2 ≤ 2*fuel H x y a b := by
  unfold childFuel
  rw [shift,shift]
  by_cases p : x%2 = y%2
  · have t := tick ab (Nat.le_of_lt l) p (x:=x) (y:=y)
    unfold fuel
    rw [show b+y%2-(a+x%2) = b-a by omega,show b+(1-y%2)-(a+(1-x%2)) = b-a by omega]
    omega
  have t := extra H (step x) (step y) (a+x%2) (b+y%2)
  have s := extra H (step (x+3^a)) (step (y+3^b)) (a+(1-x%2)) (b+(1-y%2))
  have w := bend H (b-a) (by omega) l
  have u : energy H (b-a) ≤ fuel H x y a b := Nat.le_add_right ..
  by_cases r : x%2 = 0
  · rw [show b+y%2-(a+x%2) = b-a+1 by omega] at t
    rw [show b+(1-y%2)-(a+(1-x%2)) = b-a-1 by omega] at s
    omega
  rw [show b+y%2-(a+x%2) = b-a-1 by omega] at t
  rw [show b+(1-y%2)-(a+(1-x%2)) = b-a+1 by omega] at s
  omega

def apart (x y a b : Nat) : Nat → Nat
  | 0 => if a < b then 1 else 0
  | k+1 => if a < b then apart (step x) (step y) (a+x%2) (b+y%2) k else 0

def count (x y a b k : Nat) :=
  total (fun j => apart (x+3^a*j) (y+3^b*j) a b k) 0 (2^k)

theorem half (x a j : Nat) : step (x+3^a*(2*j)) = step x + 3^(a+x%2)*j := by
  rw [Nat.mul_left_comm, Nat.pow_add,Nat.mul_right_comm (3^a)]
  generalize 3^a*j = n
  by_cases e : x%2 = 0
  · rw [e]; simp only [Nat.pow_zero,Nat.mul_one]
    unfold step; split <;> omega
  rw [show x%2 = 1 by omega,Nat.pow_one,Nat.mul_comm n]
  unfold step; split <;> omega

theorem split_sum (f : Nat → Nat) (m : Nat) :
    total f 0 (2*m) = total (fun j => f (2*j)) 0 m + total (fun j => f (2*j+1)) 0 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ]; simp only [total,ih]
    simp only [Nat.zero_add]; omega

def childCount (x y a b k : Nat) := count (step x) (step y) (a+x%2) (b+y%2) k

theorem divide (x y a b k : Nat) (ab : a < b) :
    count x y a b (k+1) = childCount x y a b k + childCount (x+3^a) (y+3^b) a b k := by
  have e (u v j : Nat) :
      apart (u+3^a*(2*j)) (v+3^b*(2*j)) a b (k+1) =
      apart (step u+3^(a+u%2)*j) (step v+3^(b+v%2)*j) (a+u%2) (b+v%2) k := by
    rw [apart,ite_eq_left ab,half,half,Nat.mul_left_comm (3^a),Nat.mul_left_comm (3^b),
      Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
  unfold childCount count
  rw [Nat.pow_succ',split_sum]
  congr 2
  · exact funext (e x y)
  · funext j
    rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc y,Nat.add_right_comm,Nat.add_right_comm y]
    exact e _ _ _

theorem bounded (x y a b k : Nat) : count x y a b k ≤ 2^k := by
  have h (u v t : Nat) : apart u v a b t ≤ 1 := by
    induction t generalizing u v a b with
    | zero => rw [apart]; split <;> omega
    | succ t ih => rw [apart]; split
                   · apply ih
                   · omega
  unfold count
  simpa only [sum_constant,Nat.mul_one] using
    sum_mono (f:=fun j => apart (x+3^a*j) (y+3^b*j) a b k) (g:=fun _ => 1)
      0 (2^k) (fun _ => h _ _ _)

theorem estimate (H k x y a b : Nat) (time : k ≤ (4*H+1)*H^2) :
    k*count x y a b k ≤ 2^k*fuel H x y a b := by
  induction k generalizing x y a b with
  | zero => simp
  | succ k ih =>
    by_cases ab : a < b
    case neg =>
      simp only [count,apart,ab,↓reduceIte,sum_constant,Nat.mul_zero,Nat.zero_le]
    by_cases l : b-a < H
    case neg =>
      have t : k+1 ≤ fuel H x y a b := by
        unfold fuel energy
        rw [Nat.sub_eq_zero_of_le (by omega : H ≤ b-a)]
        simpa using Nat.le_trans time (Nat.le_add_right _ (2*delay x y (cap H (b-a))))
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (bounded ..) t
    have e (u v : Nat) : k*childCount u v a b k ≤ 2^k*childFuel H u v a b :=
      ih _ _ _ _ (by omega)
    have w := Nat.add_le_add (e x y) (e (x+3^a) (y+3^b))
    rw [← Nat.mul_add,← Nat.mul_add,← divide _ _ _ _ _ ab] at w
    have t := Nat.add_le_add w (bounded x y a b (k+1))
    rw [← Nat.succ_mul,Nat.pow_succ,← Nat.mul_add] at t
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans t (Nat.mul_le_mul_left _ (drift _ _ _ _ _ ab l))

def duration (H : Nat) := (4*H+1)*H^2

theorem fraction (H x y : Nat) (p : 0 < H) :
    H*count x y 0 1 (duration H) ≤ 2*2^(duration H) := by
  have t := estimate H (duration H) x y 0 1 (Nat.le_refl _)
  have f : fuel H x y 0 1 ≤ (4*H+1)*H*2 := by
    apply Nat.le_trans (extra ..)
    unfold energy
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le p
    rw [Nat.add_comm 1 j]
    simp only [Nat.sub_zero,Nat.add_sub_cancel,Nat.pow_two,Nat.add_mul,Nat.mul_add,
      Nat.one_mul,Nat.mul_one,Nat.mul_sub]
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by omega : 0 < 4*H+1) p)
  rw [← Nat.mul_assoc,Nat.mul_assoc (4*H+1) H H,← Nat.pow_two]
  exact Nat.le_trans t (Nat.le_trans (Nat.mul_le_mul_left _ f) (Nat.le_of_eq (by ac_rfl)))

theorem apart_spec (x y a b k : Nat) :
    apart x y a b k = 1 ↔ ∀ t ≤ k, a+odds x t < b+odds y t := by
  induction k generalizing x y a b with
  | zero => simp [apart,odds]
  | succ k ih =>
    rw [apart]
    split
    · rename_i h
      rw [ih]
      constructor
      · intro w t ht
        cases t with
        | zero => simpa [odds] using h
        | succ t => simpa only [odds,Nat.add_assoc] using w t (by omega)
      · intro w t ht
        simpa only [odds,Nat.add_assoc] using w (t+1) (by omega)
    · rename_i h
      exact iff_of_false (by decide) (fun w => h (by simpa [odds] using w 0 (by omega)))

-- After the initial even and odd steps, the two states are i and 3i+2.
def unbalanced (i k : Nat) := apart i (3*i+2) 0 1 k

theorem unbalanced_spec (i k : Nat) :
    unbalanced i k = 1 ↔ ∀ t ≤ k, odds (2*i) (t+1) < odds (2*i+1) (t+1) := by
  have e : step (2*i) = i := by unfold step; split <;> omega
  have o : step (2*i+1) = 3*i+2 := by unfold step; split <;> omega
  simp only [unbalanced,apart_spec,odds,e,o,show 2*i%2 = 0 by omega,
    show (2*i+1)%2 = 1 by omega]

theorem unbalanced_bit (i k : Nat) : unbalanced i k = 0 ∨ unbalanced i k = 1 := by
  have h (x y a b t : Nat) : apart x y a b t = 0 ∨ apart x y a b t = 1 := by
    induction t generalizing x y a b with
    | zero => rw [apart]; split <;> simp
    | succ t ih => rw [apart]; split
                   · apply ih
                   · simp
  exact h ..

theorem balance_time (i k : Nat) : unbalanced i k = 0 ↔
    ∃ t ≤ k, odds (2*i) (t+1) = odds (2*i+1) (t+1) := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have r (t : Nat) (l : t ≤ k) : odds (2*i) (t+1) < odds (2*i+1) (t+1) := by
      induction t with
      | zero => simp only [odds]; omega
      | succ t ih =>
        have a := ih (by omega)
        have b : odds (2*i) (t+1+1) ≠ odds (2*i+1) (t+1+1) := fun e => no ⟨_,l,e⟩
        have one (n : Nat) : odds n 1 = n%2 := by simp [odds]
        rw [odds_add,odds_add (2*i+1),one,one] at b ⊢
        omega
    have := (unbalanced_spec ..).mpr r
    omega
  · rintro ⟨t,l,e⟩
    exact (unbalanced_bit i k).resolve_right (fun h => (Nat.ne_of_lt
      ((unbalanced_spec ..).mp h t l)) e)

theorem return_bound (H m : Nat) (p : 0 < H) :
    H*total (fun i => unbalanced i (duration H)) m (2^(duration H)) ≤ 2*2^(duration H) := by
  have t := fraction H m (3*m+2) p
  have e (k n : Nat) : total (fun i => unbalanced i k) m n =
      total (fun j => apart (m+3^0*j) (3*m+2+3^1*j) 0 1 k) 0 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [total,ih]
      simp only [unbalanced,Nat.zero_add,Nat.pow_zero,Nat.one_mul,Nat.pow_one,
        Nat.mul_add,Nat.add_right_comm (3*m) 2]
  rw [e]
  exact t

theorem offset_example :
    unbalanced 24 5 = 0 ∧ run 48 6 = 8 ∧ run 49 6 = 7 ∧ separated 24 6 = 1 := by
  decide +kernel

end Collatz.Return
