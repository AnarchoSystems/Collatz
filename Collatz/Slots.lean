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

end Collatz.Slots
