import Collatz.Fiber

/-! Mixed-slot classes of parity words (queue item F2, step 1).

A class is a list of blocks: fixed bits and mixed slots. A mixed slot with
choice c reads 10 for c = false and 01 for c = true. The ones-count does
not depend on the choices, and the correction is affine in them:
C(fill bs cs) = C(fill bs []) + Σ c_j 2^(p_j) 3^(s_j), where p_j is the
slot's position and s_j the number of ones after it (`correction_fill`).
Consecutive slots satisfy 3^(s_j − s_(j+1)) a_(j+1) = 2^(p_(j+1) − p_j) a_j,
with 1 ≤ s_j − s_(j+1) < p_(j+1) − p_j (`slots_chain`). -/
namespace Collatz.Slots
open Family

inductive Blk
  | bit (h : Bool)
  | mix

open Blk

/-- Expand blocks with choices; missing choices count as false. -/
def fill : List Blk → List Bool → List Bool
  | [], _ => []
  | bit h :: r, cs => h :: fill r cs
  | mix :: r, [] => true :: false :: fill r []
  | mix :: r, c :: cs => (!c) :: c :: fill r cs

/-- The ones-count of every filling. -/
def ones : List Blk → Nat
  | [] => 0
  | bit h :: r => h.toNat + ones r
  | mix :: r => 1 + ones r

/-- The length of every filling. -/
def len : List Blk → Nat
  | [] => 0
  | bit _ :: r => 1 + len r
  | mix :: r => 2 + len r

/-- Position and ones-after of each mixed slot, front to back. -/
def slots : List Blk → List (Nat × Nat)
  | [] => []
  | bit _ :: r => (slots r).map (fun ps => (ps.1+1, ps.2))
  | mix :: r => (0, ones r) :: (slots r).map (fun ps => (ps.1+2, ps.2))

/-- Σ c_j 2^(p_j) 3^(s_j). -/
def dot : List Bool → List (Nat × Nat) → Nat
  | c :: cs, ps :: L => c.toNat * (2^ps.1 * 3^ps.2) + dot cs L
  | _, _ => 0

theorem count_fill : ∀ (bs : List Blk) (cs : List Bool), count (fill bs cs) = ones bs
  | [], _ => rfl
  | bit h :: r, cs => by simp [fill, count, ones, count_fill r cs]
  | mix :: r, [] => by simp [fill, count, ones, count_fill r []] <;> omega
  | mix :: r, c :: cs => by cases c <;> simp [fill, count, ones, count_fill r cs] <;> omega

theorem length_fill : ∀ (bs : List Blk) (cs : List Bool), (fill bs cs).length = len bs
  | [], _ => rfl
  | bit h :: r, cs => by simp [fill, len, length_fill r cs] <;> omega
  | mix :: r, [] => by simp [fill, len, length_fill r []] <;> omega
  | mix :: r, c :: cs => by simp [fill, len, length_fill r cs] <;> omega

theorem dot_shift (k : Nat) : ∀ (cs : List Bool) (L : List (Nat × Nat)),
    dot cs (L.map (fun ps => (ps.1+k, ps.2))) = 2^k * dot cs L
  | [], _ => by simp [dot]
  | _ :: _, [] => by simp [dot]
  | c :: cs, ps :: L => by
    simp only [List.map, dot, dot_shift k cs L, Nat.pow_add, Nat.mul_add]
    cases c
    · simp
    · simp only [Bool.toNat_true, Nat.one_mul]
      rw [Nat.mul_comm (2^ps.fst) (2^k), Nat.mul_assoc]

theorem dot_nil (L : List (Nat × Nat)) : dot [] L = 0 := by cases L <;> rfl

/-- **The correction is affine in the slot choices.** -/
theorem correction_fill : ∀ (bs : List Blk) (cs : List Bool),
    Family.correction (fill bs cs) = Family.correction (fill bs []) + dot cs (slots bs)
  | [], cs => by simp [fill, slots, Family.correction]; cases cs <;> rfl
  | bit h :: r, cs => by
    simp only [fill, Family.correction, slots, dot_shift, count_fill]
    rw [correction_fill r cs]
    simp only [Nat.pow_one, Nat.mul_add]; omega
  | mix :: r, [] => by simp [dot_nil]
  | mix :: r, c :: cs => by
    simp only [fill, Family.correction, slots, dot, count_fill, dot_shift]
    rw [correction_fill r cs]
    cases c <;> simp [count, count_fill] <;> omega

/-- Every slot has its own one counted, and at most p ones before it. -/
theorem slots_bound : ∀ (bs : List Blk), ∀ ps ∈ slots bs,
    ps.2 + 1 ≤ ones bs ∧ ones bs ≤ ps.2 + ps.1 + 1
  | [], _, h => by simp [slots] at h
  | bit h :: r, ps, hm => by
    simp only [slots, List.mem_map] at hm
    obtain ⟨q, hq, rfl⟩ := hm
    have := slots_bound r q hq
    cases h <;> simp [ones] <;> omega
  | mix :: r, ps, hm => by
    simp only [slots, List.mem_cons, List.mem_map] at hm
    rcases hm with rfl | ⟨q, hq, rfl⟩
    · simp [ones]; omega
    · have := slots_bound r q hq
      simp [ones]; omega

/-- Consecutive slots: position grows by at least 2, ones-after drop by
e ≥ 1, and e < the position gap. -/
def Step (a b : Nat × Nat) : Prop :=
  a.1 + 2 ≤ b.1 ∧ b.2 + 1 ≤ a.2 ∧ a.2 - b.2 + 1 ≤ b.1 - a.1

/-- Every adjacent pair of the list is a `Step`. -/
def Steps : List (Nat × Nat) → Prop
  | a :: b :: L => Step a b ∧ Steps (b :: L)
  | _ => True

theorem chain_shift (k : Nat) : ∀ L : List (Nat × Nat), Steps L →
    Steps (L.map (fun ps => (ps.1+k, ps.2)))
  | [], _ => trivial
  | [_], _ => trivial
  | a :: b :: L, h => by
    obtain ⟨⟨h1, h2, h3⟩, t⟩ := h
    have := chain_shift k (b :: L) t
    exact ⟨⟨by simp <;> omega, by simp <;> omega, by simp <;> omega⟩, this⟩

theorem slots_chain : ∀ bs : List Blk, Steps (slots bs)
  | [] => trivial
  | bit _ :: r => chain_shift 1 _ (slots_chain r)
  | mix :: r => by
    simp only [slots]
    have t := chain_shift 2 _ (slots_chain r)
    cases hs : slots r with
    | nil => trivial
    | cons q L =>
      rw [hs] at t
      have b := slots_bound r q (by rw [hs]; exact List.mem_cons_self ..)
      exact ⟨⟨by simp <;> omega, by simp <;> omega, by simp <;> omega⟩, t⟩

/-- `Steps` at an index. -/
theorem steps_getD : ∀ (L : List (Nat × Nat)) (k : Nat), Steps L → k+1 < L.length →
    Step (L.getD k (0,0)) (L.getD (k+1) (0,0))
  | [], _, _, h => by simp at h
  | [_], _, _, h => by simp at h
  | a :: b :: L, 0, h, _ => by simpa using h.1
  | a :: b :: L, k+1, h, hk => by
    have := steps_getD (b :: L) k h.2 (by simp at hk ⊢; omega)
    simpa using this

/-- Fillings with full-length choices are distinct. -/
theorem fill_inj : ∀ (bs : List Blk) (cs cs' : List Bool),
    cs.length = (slots bs).length → cs'.length = (slots bs).length →
    fill bs cs = fill bs cs' → cs = cs'
  | [], [], [], _, _, _ => rfl
  | [], _::_, _, h, _, _ => by simp [slots] at h
  | [], [], _::_, _, h, _ => by simp [slots] at h
  | bit _ :: r, cs, cs', h, h', e => by
    simp only [fill, List.cons.injEq, true_and] at e
    exact fill_inj r cs cs' (by simpa [slots] using h) (by simpa [slots] using h') e
  | mix :: r, [], _, h, _, _ => by simp [slots] at h
  | mix :: r, _, [], _, h, _ => by simp [slots] at h
  | mix :: r, c :: cs, c' :: cs', h, h', e => by
    simp only [fill, List.cons.injEq] at e
    obtain ⟨_, rfl, e⟩ := e
    rw [fill_inj r cs cs' (by simpa [slots] using h) (by simpa [slots] using h') e]

/-- Over one class the correction determines the choices. -/
theorem correction_fill_inj (bs : List Blk) (cs cs' : List Bool)
    (h : cs.length = (slots bs).length) (h' : cs'.length = (slots bs).length)
    (e : Family.correction (fill bs cs) = Family.correction (fill bs cs')) : cs = cs' :=
  fill_inj bs cs cs' h h' (Fiber.correction_inj (by rw [length_fill, length_fill])
    (by rw [count_fill, count_fill]) e)

/-- Positions grow and ones-after counts shrink along the slots. -/
theorem steps_mono (L : List (Nat × Nat)) (h : Steps L) (i : Nat) : ∀ j, i ≤ j → j < L.length →
    (L.getD i (0,0)).1 ≤ (L.getD j (0,0)).1 ∧ (L.getD j (0,0)).2 ≤ (L.getD i (0,0)).2
  | j, hij, hj => by
    induction j with
    | zero => have : i = 0 := by omega
              subst this; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hij with e | lt
      · subst e; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · obtain ⟨a, b⟩ := ih (by omega) (by omega)
        obtain ⟨s1, s2, _⟩ := steps_getD L j h hj
        exact ⟨by omega, by omega⟩

/-! ### Block classes: each chunk of free bits is preceded by a mixed slot. -/

def cls : List (List Bool) → List Blk
  | [] => []
  | x :: xs => mix :: (x.map bit ++ cls xs)

theorem ones_bits (x : List Bool) (r : List Blk) : ones (x.map bit ++ r) = count x + ones r := by
  induction x with
  | nil => simp [count]
  | cons h x ih => simp only [List.map, List.cons_append, ones, ih, count]; omega

theorem slots_bits (x : List Bool) (r : List Blk) :
    slots (x.map bit ++ r) = (slots r).map (fun ps => (ps.1 + x.length, ps.2)) := by
  induction x with
  | nil => simp
  | cons h x ih =>
    simp only [List.map, List.cons_append, slots, ih, List.map_map, List.length_cons]
    congr 1

theorem ones_cls (xs : List (List Bool)) : ones (cls xs) = xs.length + (xs.map count).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [cls, ones, ones_bits, ih, List.length_cons, List.map, List.sum_cons]; omega

theorem slots_cls_cons (x : List Bool) (xs : List (List Bool)) :
    slots (cls (x :: xs)) = (0, count x + ones (cls xs)) ::
      (slots (cls xs)).map (fun ps => (ps.1 + (2 + x.length), ps.2)) := by
  simp only [cls, slots, ones_bits, slots_bits, List.map_map]
  congr 1; congr 1; funext ps; simp [Function.comp] <;> omega

theorem length_slots_cls (xs : List (List Bool)) : (slots (cls xs)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [slots_cls_cons]; simp [ih]

theorem getD_map_lt (f : Nat × Nat → Nat × Nat) : ∀ (L : List (Nat × Nat)) (j : Nat),
    j < L.length → (L.map f).getD j (0,0) = f (L.getD j (0,0))
  | [], _, h => by simp at h
  | _ :: _, 0, _ => rfl
  | _ :: L, j+1, h => by
    simp only [List.map, List.getD_cons_succ]
    exact getD_map_lt f L j (by simp at h; omega)

/-- Closed form of the slots of a block class with chunks of length c. -/
theorem slots_cls_getD (c : Nat) : ∀ (xs : List (List Bool)), (∀ x ∈ xs, x.length = c) →
    ∀ j, j < xs.length → (slots (cls xs)).getD j (0,0) =
      (j*(c+2), count (xs.getD j []) + ones (cls (xs.drop (j+1))))
  | [], _, j, h => by simp at h
  | x :: xs, hc, 0, _ => by rw [slots_cls_cons]; simp
  | x :: xs, hc, j+1, h => by
    have hj : j < xs.length := by simp at h; omega
    have ih := slots_cls_getD c xs (fun y hy => hc y (List.mem_cons_of_mem _ hy)) j hj
    have lx : x.length = c := hc x (List.mem_cons_self ..)
    rw [slots_cls_cons]
    have hl : j < (slots (cls xs)).length := by rw [length_slots_cls]; exact hj
    simp only [List.getD_cons_succ]
    rw [getD_map_lt _ _ _ hl, ih, lx]
    simp only [List.drop_succ_cons]
    congr 1; rw [Nat.succ_mul]; omega

/-- Fillings of block classes determine the chunks and the choices. -/
theorem fill_cls_inj : ∀ (xs xs' : List (List Bool)) (cs cs' : List Bool) (c : Nat),
    (∀ x ∈ xs, x.length = c) → (∀ x ∈ xs', x.length = c) → xs.length = xs'.length →
    cs.length = xs.length → cs'.length = xs'.length →
    fill (cls xs) cs = fill (cls xs') cs' → xs = xs' ∧ cs = cs'
  | [], [], [], [], _, _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | x :: xs, x' :: xs', d :: cs, d' :: cs', c, h, h', hl, hc, hc', e => by
    simp only [cls, fill] at e
    simp only [List.cons.injEq] at e
    obtain ⟨_, rfl, e⟩ := e
    have fb : ∀ (y : List Bool) (r : List Blk) (cs : List Bool), fill (y.map bit ++ r) cs = y ++ fill r cs := by
      intro y r cs; induction y with
      | nil => rfl
      | cons a y ih => simp [fill, ih]
    rw [fb, fb] at e
    have lx := h x (List.mem_cons_self ..)
    have lx' := h' x' (List.mem_cons_self ..)
    have ex : x = x' := by
      have := congrArg (List.take c) e
      rwa [List.take_left' lx, List.take_left' lx'] at this
    subst ex
    have := List.append_cancel_left e
    obtain ⟨r1, r2⟩ := fill_cls_inj xs xs' cs cs' c (fun y hy => h y (List.mem_cons_of_mem _ hy))
      (fun y hy => h' y (List.mem_cons_of_mem _ hy)) (by simpa using hl) (by simpa using hc)
      (by simpa using hc') this
    exact ⟨by rw [r1], by rw [r2]⟩
  | [], _ :: _, _, _, _, _, _, hl, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, _, _, hl, _, _, _ => by simp at hl
  | [], [], _ :: _, _, _, _, _, _, hc, _, _ => by simp at hc
  | [], [], [], _ :: _, _, _, _, _, _, hc', _ => by simp at hc'
  | _ :: _, _ :: _, [], _, _, _, _, _, hc, _, _ => by simp at hc
  | _ :: _, _ :: _, _ :: _, [], _, _, _, _, _, hc', _ => by simp at hc'

theorem ones_cls_drop : ∀ (xs : List (List Bool)) (j : Nat), j < xs.length →
    ones (cls (xs.drop j)) = 1 + count (xs.getD j []) + ones (cls (xs.drop (j+1)))
  | [], _, h => by simp at h
  | x :: xs, 0, _ => by simp [cls, ones, ones_bits]; omega
  | x :: xs, j+1, h => by
    simp only [List.drop_succ_cons, List.getD_cons_succ]
    exact ones_cls_drop xs j (by simp at h; omega)

theorem ones_cls_drop_le (c : Nat) (xs : List (List Bool)) (hc : ∀ x ∈ xs, x.length = c)
    (i : Nat) : ∀ d, i + d ≤ xs.length →
    ones (cls (xs.drop i)) ≤ d*(c+1) + ones (cls (xs.drop (i+d)))
  | 0, _ => by simp
  | d+1, h => by
    have ih := ones_cls_drop_le c xs hc i d (by omega)
    have e := ones_cls_drop xs (i+d) (by omega)
    have cx : count (xs.getD (i+d) []) ≤ c := by
      have hl : i + d < xs.length := by omega
      have : xs.getD (i+d) [] ∈ xs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
      exact Nat.le_trans (Combined.count_le _) (Nat.le_of_eq (hc _ this))
    rw [show i + (d+1) = i + d + 1 by omega]
    rw [Nat.succ_mul]; omega

theorem fill_bits (y : List Bool) (r : List Blk) (cs : List Bool) :
    fill (y.map bit ++ r) cs = y ++ fill r cs := by
  induction y with
  | nil => rfl
  | cons a y ih => simp [fill, ih]

theorem len_bits (y : List Bool) (r : List Blk) : len (y.map bit ++ r) = y.length + len r := by
  induction y with
  | nil => simp
  | cons a y ih => simp only [List.map, List.cons_append, len, ih, List.length_cons]; omega

theorem len_cls (c : Nat) : ∀ xs : List (List Bool), (∀ x ∈ xs, x.length = c) →
    len (cls xs) = xs.length*(c+2)
  | [], _ => by simp [cls, len]
  | x :: xs, h => by
    simp only [cls, len, len_bits, List.length_cons]
    rw [len_cls c xs (fun y hy => h y (List.mem_cons_of_mem _ hy)), h x (List.mem_cons_self ..),
      Nat.succ_mul]; omega

theorem count_zeros (k : Nat) : count (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, count, ih]

end Collatz.Slots
