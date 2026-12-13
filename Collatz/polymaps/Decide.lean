import Collatz.polymaps.Polymaps

/-!
# Semantic dichotomy versus decision procedures for divisor-chain maps

Computability side of the residue-polynomial classification (R11,
`Collatz/polymaps/COMPUTABILITY.md`). For `T x = x/2` (even `x`) and
`T x = x * h x` (odd `x`) the odd points of every orbit are exactly the
terms of the *chain* `c ↦ c * oddPart (h c)` started at `oddPart x`
(`orbit_shape`, `odd_point_chain`). Hence

* `periodic_iff_chain`: the orbit of `x > 0` is eventually periodic iff some
  chain term `c` has `h c` a power of two;
* `decide_correct`: if every odd `y` with `h y` a power of two satisfies
  `y ≤ M`, the Boolean `decideBounded h M x` decides eventual periodicity
  (an explicit algorithm: at most `M+1` chain steps);
* `halting_reduction`: for an arbitrary step predicate `halts n i`
  ("machine `n` halts within `i` steps"), an explicit computable `h` with
  values in `{2,3}` makes the orbit of `6n+1` eventually periodic iff
  `∃ i, halts n i`. With a universal machine this is the halting problem,
  so the dichotomy alone gives no decision procedure: decidability comes
  from the arithmetic of `h` (e.g. finiteness of the power-of-two values
  of a polynomial), not from the chain invariant.
-/

namespace Collatz.Polymaps

/-- One step of the odd-part chain. -/
def cstep (h : Nat → Nat) (c : Nat) : Nat := c * oddPart (h c)

/-- The odd-part chain started at `c`. -/
def citer (h : Nat → Nat) (c : Nat) : Nat → Nat
  | 0 => c
  | i+1 => cstep h (citer h c i)

theorem oddPart_two_pow (e : Nat) : oddPart (2^e) = 1 := by
  induction e with
  | zero => rw [Nat.pow_zero, oddPart_odd (by decide)]
  | succ e ih =>
    rw [← oddPart_even (show 2^(e+1) % 2 = 0 by rw [Nat.pow_succ, Nat.mul_mod_left]),
      Nat.pow_succ, Nat.mul_div_cancel _ (by decide), ih]

theorem mul_odd {a b : Nat} (ha : a % 2 = 1) (hb : b % 2 = 1) : a * b % 2 = 1 := by
  rw [Nat.mul_mod, ha, hb]

theorem citer_odd {h : Nat → Nat} (hp : Pos h) {c : Nat} (hc : c % 2 = 1) (i : Nat) :
    citer h c i % 2 = 1 := by
  induction i with
  | zero => exact hc
  | succ i ih =>
    obtain ⟨_, _, ho⟩ := decomp (h (citer h c i)) (hp _ ih)
    exact mul_odd ih ho

/-- Every orbit point is a power of two times a chain term. -/
theorem orbit_shape {h : Nat → Nat} (hp : Pos h) {x : Nat} (pos : 0 < x) (n : Nat) :
    ∃ i j, orbit h x n = 2^j * citer h (oddPart x) i := by
  obtain ⟨_, _, co⟩ := decomp x pos
  induction n with
  | zero =>
    obtain ⟨e, he, _⟩ := decomp x pos
    exact ⟨0, e, he⟩
  | succ n ih =>
    obtain ⟨i, j, hij⟩ := ih
    have ci := citer_odd hp co i
    cases j with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul] at hij
      have od : orbit h x n % 2 = 1 := by rw [hij]; exact ci
      obtain ⟨e, he, _⟩ := decomp (h (citer h (oddPart x) i)) (hp _ ci)
      refine ⟨i+1, e, ?_⟩
      show T h (orbit h x n) = 2^e * cstep h (citer h (oddPart x) i)
      rw [T_odd h od, hij, cstep]
      conv => lhs; rw [he]
      rw [Nat.mul_left_comm]
    | succ j =>
      have ev : orbit h x n % 2 = 0 := by
        rw [hij, Nat.pow_succ, Nat.mul_comm (2^j) 2, Nat.mul_assoc, Nat.mul_mod_right]
      refine ⟨i, j, ?_⟩
      show T h (orbit h x n) = _
      rw [T_even h ev, hij, Nat.pow_succ, Nat.mul_comm (2^j) 2, Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (by decide)]

/-- The odd points of an orbit are chain terms. -/
theorem odd_point_chain {h : Nat → Nat} (hp : Pos h) {x : Nat} (pos : 0 < x) {n : Nat}
    (od : orbit h x n % 2 = 1) : ∃ i, orbit h x n = citer h (oddPart x) i := by
  obtain ⟨i, j, hij⟩ := orbit_shape hp pos n
  cases j with
  | zero => exact ⟨i, by rw [hij, Nat.pow_zero, Nat.one_mul]⟩
  | succ j =>
    exfalso
    rw [hij, Nat.pow_succ, Nat.mul_comm (2^j) 2, Nat.mul_assoc, Nat.mul_mod_right] at od
    exact absurd od (by decide)

/-- Every chain term is visited by the orbit. -/
theorem chain_visited {h : Nat → Nat} (hp : Pos h) {x : Nat} (pos : 0 < x) (i : Nat) :
    ∃ n, orbit h x n = citer h (oddPart x) i := by
  obtain ⟨_, _, co⟩ := decomp x pos
  induction i with
  | zero =>
    obtain ⟨e, he, _⟩ := decomp x pos
    exact ⟨e, by conv => lhs; rw [he]
                 exact halvings h _ e⟩
  | succ i ih =>
    obtain ⟨n, hn⟩ := ih
    have ci := citer_odd hp co i
    obtain ⟨e, he, _⟩ := decomp (h (citer h (oddPart x) i)) (hp _ ci)
    refine ⟨n + 1 + e, ?_⟩
    rw [orbit_add]
    have : orbit h x (n + 1) = 2^e * cstep h (citer h (oddPart x) i) := by
      show T h (orbit h x n) = _
      rw [hn, T_odd h ci, cstep]
      conv => lhs; rw [he]
      rw [Nat.mul_left_comm]
    rw [this, halvings]; rfl

/-- An eventually periodic orbit cannot tend to infinity. -/
theorem periodic_not_escape {h : Nat → Nat} {x n p : Nat} (pp : 0 < p)
    (per : orbit h x (n + p) = orbit h x n)
    (esc : ∀ B, ∃ N, ∀ m, N ≤ m → B < orbit h x m) : False := by
  have rep : ∀ k, orbit h x (n + k * p) = orbit h x n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, orbit_add, ih, ← orbit_add, per]
  obtain ⟨N, hN⟩ := esc (orbit h x n)
  have := hN (n + N * p) (by
    have : N ≤ N * p := Nat.le_mul_of_pos_right N pp
    omega)
  rw [rep] at this
  exact Nat.lt_irrefl _ this

/-- **Eventual periodicity is a chain property.** -/
theorem periodic_iff_chain {h : Nat → Nat} (hp : Pos h) {x : Nat} (pos : 0 < x) :
    (∃ n p, 0 < p ∧ orbit h x (n + p) = orbit h x n) ↔
    ∃ i, oddPart (h (citer h (oddPart x) i)) = 1 := by
  obtain ⟨_, _, co⟩ := decomp x pos
  constructor
  · rintro ⟨n, p, pp, per⟩
    rcases dichotomy hp pos with ⟨m, e, od, he⟩ | esc
    · obtain ⟨i, hi⟩ := odd_point_chain hp pos od
      refine ⟨i, ?_⟩
      rw [← hi, he, oddPart_two_pow]
    · exact (periodic_not_escape pp per esc).elim
  · rintro ⟨i, hi⟩
    obtain ⟨n, hn⟩ := chain_visited hp pos i
    have ci := citer_odd hp co i
    obtain ⟨e, he⟩ := oddPart_eq_one (hp _ ci) hi
    rw [← hn] at ci he
    exact ⟨n, 1 + e, by omega, eventually_periodic ci he⟩

/-- A least witness below any witness (decidable predicates). -/
theorem least_witness (P : Nat → Prop) [DecidablePred P] {i : Nat} (hi : P i) :
    ∃ j, j ≤ i ∧ P j ∧ ∀ k, k < j → ¬ P k := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases ex : ∃ k, k < i ∧ P k
    · obtain ⟨k, hk, pk⟩ := ex
      obtain ⟨j, hj, pj, hmin⟩ := ih k hk pk
      exact ⟨j, by omega, pj, hmin⟩
    · exact ⟨i, Nat.le_refl i, hi, fun k hk pk => ex ⟨k, hk, pk⟩⟩

/-- Before the chain reaches a power-of-two value it grows by a factor ≥ 3. -/
theorem citer_grows {h : Nat → Nat} (hp : Pos h) {c : Nat} (hc : c % 2 = 1) (i : Nat)
    (before : ∀ k, k < i → oddPart (h (citer h c k)) ≠ 1) : i + 1 ≤ citer h c i := by
  induction i with
  | zero => show 1 ≤ c; omega
  | succ i ih =>
    have ih := ih (fun k hk => before k (by omega))
    have ci := citer_odd hp hc i
    obtain ⟨_, _, ho⟩ := decomp (h (citer h c i)) (hp _ ci)
    have ne := before i (by omega)
    have three : 3 ≤ oddPart (h (citer h c i)) := by omega
    show i + 2 ≤ citer h c i * oddPart (h (citer h c i))
    have := Nat.mul_le_mul_left (citer h c i) three
    omega

theorem citer_shift (h : Nat → Nat) (c i : Nat) : citer h (cstep h c) i = citer h c (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih => show cstep h (citer h (cstep h c) i) = cstep h (citer h c (i+1)); rw [ih]

theorem citer_mono {h : Nat → Nat} (hp : Pos h) {c : Nat} (hc : c % 2 = 1) {k l : Nat}
    (hkl : k ≤ l) : citer h c k ≤ citer h c l := by
  induction l with
  | zero => rw [show k = 0 by omega]; exact Nat.le_refl _
  | succ l ih =>
    rcases Nat.eq_or_lt_of_le hkl with e | lt
    · rw [e]; exact Nat.le_refl _
    · have ci := citer_odd hp hc l
      have : 0 < oddPart (h (citer h c l)) := oddPart_pos (hp _ ci)
      have := Nat.le_mul_of_pos_right (citer h c l) this
      exact Nat.le_trans (ih (by omega)) this

/-- Follow the chain while it stays `≤ M`, for at most `f` steps. -/
def chainSearch (h : Nat → Nat) (M : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f+1, c => if M < c then false else
      if oddPart (h c) == 1 then true else chainSearch h M f (cstep h c)

/-- The decision procedure: follow the chain from `oddPart x` while it stays
`≤ M` (at most `M+1` steps). -/
def decideBounded (h : Nat → Nat) (M x : Nat) : Bool := chainSearch h M (M + 1) (oddPart x)

theorem chainSearch_sound (h : Nat → Nat) (M : Nat) (f c : Nat) (hs : chainSearch h M f c = true) :
    ∃ i, oddPart (h (citer h c i)) = 1 := by
  induction f generalizing c with
  | zero => simp [chainSearch] at hs
  | succ f ih =>
    unfold chainSearch at hs
    split at hs
    · simp at hs
    · split at hs
      · rename_i e; exact ⟨0, by show oddPart (h c) = 1; simpa using e⟩
      · obtain ⟨i, hi⟩ := ih _ hs
        exact ⟨i+1, by rw [← citer_shift]; exact hi⟩

theorem chainSearch_complete {h : Nat → Nat} (hp : Pos h) (M : Nat) (j : Nat) :
    ∀ f c, c % 2 = 1 → j < f → oddPart (h (citer h c j)) = 1 →
      (∀ k, k < j → oddPart (h (citer h c k)) ≠ 1) → citer h c j ≤ M →
      chainSearch h M f c = true := by
  induction j with
  | zero =>
    intro f c _ hf pj _ le
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    change c ≤ M at le
    change oddPart (h c) = 1 at pj
    unfold chainSearch
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.2 le))]
    simp [pj]
  | succ j ih =>
    intro f c hc hf pj hmin le
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have c_le : c ≤ M := Nat.le_trans (citer_mono hp hc (Nat.zero_le (j+1))) le
    have n0 := hmin 0 (by omega)
    unfold chainSearch
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_lt.2 c_le))]
    change oddPart (h c) ≠ 1 at n0
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa using n0))]
    have cs : cstep h c % 2 = 1 := citer_odd hp hc 1
    apply ih f _ cs (by omega)
    · rw [citer_shift]; exact pj
    · intro k hk; rw [citer_shift]; exact hmin (k+1) (by omega)
    · rw [citer_shift]; exact le

/-- **Correctness of the decision procedure** when the power-of-two values of
`h` on odd inputs occur only up to `M`. -/
theorem decide_correct {h : Nat → Nat} (hp : Pos h) {M : Nat}
    (fin : ∀ y e, y % 2 = 1 → h y = 2^e → y ≤ M) {x : Nat} (pos : 0 < x) :
    decideBounded h M x = true ↔ ∃ n p, 0 < p ∧ orbit h x (n + p) = orbit h x n := by
  obtain ⟨_, _, co⟩ := decomp x pos
  rw [periodic_iff_chain hp pos, decideBounded]
  constructor
  · exact chainSearch_sound h M _ _
  · rintro ⟨i, hi⟩
    obtain ⟨j, _, pj, hmin⟩ := least_witness (fun k => oddPart (h (citer h (oddPart x) k)) = 1) hi
    have grow := citer_grows hp co j hmin
    have cj := citer_odd hp co j
    obtain ⟨e, he⟩ := oddPart_eq_one (hp _ cj) pj
    have le := fin _ e cj he
    exact chainSearch_complete hp M j _ _ co (by omega) pj hmin le

/-- Example: under `RamanujanNagell` the map `x(x²+7)/8` is decided by
`decideBounded rn 181`. -/
theorem rn_decidable (RN : RamanujanNagell) {x : Nat} (pos : 0 < x) :
    decideBounded rn 181 x = true ↔ ∃ n p, 0 < p ∧ orbit rn x (n + p) = orbit rn x n := by
  apply decide_correct rn_pos _ pos
  intro y e hy he
  have per := (rn_periodic RN hy).1 ⟨1 + e, by omega, returns rn hy he⟩
  omega

/-! ## A computable `h` encoding the halting problem -/

theorem three_pow_inj {i j a b : Nat} (ha : a % 3 = 1) (hb : b % 3 = 1)
    (e : 3^i * a = 3^j * b) : i = j ∧ a = b := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simp at e; exact ⟨rfl, e⟩
    | succ j =>
      exfalso; rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at e
      have : a % 3 = 0 := by rw [e, Nat.mul_comm (3^j) 3, Nat.mul_assoc, Nat.mul_mod_right]
      omega
  | succ i ih =>
    cases j with
    | zero =>
      exfalso; rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ] at e
      have : b % 3 = 0 := by rw [← e, Nat.mul_comm (3^i) 3, Nat.mul_assoc, Nat.mul_mod_right]
      omega
    | succ j =>
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm (3^i) 3, Nat.mul_comm (3^j) 3,
        Nat.mul_assoc, Nat.mul_assoc] at e
      have := ih (Nat.eq_of_mul_eq_mul_left (by decide) e)
      exact ⟨by rw [this.1], this.2⟩

/-- Expanding factor encoding a step predicate: `2` at `3^i (6n+1)` when
`halts n i`, else `3`. Computable by bounded search. -/
def haltH (halts : Nat → Nat → Bool) (y : Nat) : Nat :=
  if (List.range (y + 1)).any (fun i => (List.range (y + 1)).any
      (fun n => y == 3^i * (6*n+1) && halts n i)) then 2 else 3

theorem haltH_cases (halts : Nat → Nat → Bool) (y : Nat) : haltH halts y = 2 ∨ haltH halts y = 3 := by
  unfold haltH; split <;> simp

theorem haltH_pos (halts : Nat → Nat → Bool) : Pos (haltH halts) := fun y _ => by
  rcases haltH_cases halts y with h | h <;> omega

theorem haltH_two {halts : Nat → Nat → Bool} {n i : Nat} :
    haltH halts (3^i * (6*n+1)) = 2 ↔ halts n i = true := by
  have big_i : i < 3^i * (6*n+1) + 1 := by
    have : i < 3^i := Nat.lt_pow_self (by decide)
    have : 3^i ≤ 3^i * (6*n+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have big_n : n < 3^i * (6*n+1) + 1 := by
    have : 6*n+1 ≤ 3^i * (6*n+1) := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    omega
  unfold haltH
  constructor
  · intro h2
    split at h2
    · rename_i hany
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hany
      obtain ⟨i', _, n', _, e, hh⟩ := hany
      have := three_pow_inj (by omega) (by omega) e
      obtain ⟨rfl, hn⟩ := this
      have : n = n' := by omega
      subst this; exact hh
    · omega
  · intro hh
    split
    · rfl
    · rename_i hany
      exfalso; apply hany
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      exact ⟨i, big_i, n, big_n, rfl, hh⟩

theorem haltH_odd (halts : Nat → Nat → Bool) (y : Nat) :
    oddPart (haltH halts y) = 1 ↔ haltH halts y = 2 := by
  rcases haltH_cases halts y with h | h <;> rw [h]
  · exact ⟨fun _ => rfl, fun _ => oddPart_two_pow 1⟩
  · rw [oddPart_odd (by decide)]; simp

theorem haltH_chain (halts : Nat → Nat → Bool) (n i : Nat)
    (before : ∀ k, k < i → haltH halts (citer (haltH halts) (6*n+1) k) ≠ 2) :
    citer (haltH halts) (6*n+1) i = 3^i * (6*n+1) := by
  induction i with
  | zero => simp [citer]
  | succ i ih =>
    have ih := ih (fun k hk => before k (by omega))
    have ne := before i (by omega)
    have three : haltH halts (citer (haltH halts) (6*n+1) i) = 3 := by
      rcases haltH_cases halts (citer (haltH halts) (6*n+1) i) with h | h
      · exact absurd h ne
      · exact h
    show citer (haltH halts) (6*n+1) i * oddPart (haltH halts (citer (haltH halts) (6*n+1) i)) = _
    rw [three, oddPart_odd (by decide), ih, Nat.pow_succ]
    rw [Nat.mul_comm (3^i) 3, Nat.mul_assoc, Nat.mul_comm (6*n+1) 3, Nat.mul_left_comm, Nat.mul_assoc]

/-- **The dichotomy does not decide.** For every step predicate `halts`, the
orbit of `6n+1` under the divisor-chain map with factor `haltH halts` is
eventually periodic iff `∃ i, halts n i`. -/
theorem halting_reduction (halts : Nat → Nat → Bool) (n : Nat) :
    (∃ m p, 0 < p ∧ orbit (haltH halts) (6*n+1) (m + p) = orbit (haltH halts) (6*n+1) m) ↔
    ∃ i, halts n i = true := by
  have pos : 0 < 6*n+1 := by omega
  have od : (6*n+1) % 2 = 1 := by omega
  rw [periodic_iff_chain (haltH_pos halts) pos, oddPart_odd od]
  simp only [haltH_odd]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, _, pj, hmin⟩ := least_witness
      (fun k => haltH halts (citer (haltH halts) (6*n+1) k) = 2) hi
    rw [haltH_chain halts n j hmin] at pj
    exact ⟨j, haltH_two.1 pj⟩
  · rintro ⟨i, hi⟩
    by_cases early : ∃ k, k < i ∧ haltH halts (citer (haltH halts) (6*n+1) k) = 2
    · obtain ⟨k, _, hk⟩ := early; exact ⟨k, hk⟩
    · refine ⟨i, ?_⟩
      rw [haltH_chain halts n i (fun k hk e => early ⟨k, hk, e⟩)]
      exact haltH_two.2 hi

end Collatz.Polymaps
