/-!
# Divisor chains in residue-polynomial maps

Maps of the form `T x = x/2` for even `x` and `T x = x * h x` for odd `x`
(prompt `2026-12-13-classify-residue-polynomial-maps`, notes in
`obstructions/polymaps/POLYMAPS.md`). The odd parts along any orbit form a divisibility
chain. Consequences, all with no external hypotheses:

* an odd `y` is periodic iff `h y` is a power of two (`periodic_iff`);
* every orbit from `x > 0` either reaches such a point or tends to
  infinity (`dichotomy`);
* the triangular map `h x = (x+1)/2` has exactly the Mersenne cycles;
* the map `h x = (x^2+7)/8` has exactly five cycles and the orbit of `x`
  is bounded iff the odd part of `x` is 1, 3, 5, 11 or 181, under the
  named hypothesis `RamanujanNagell` (Nagell 1948);
* the orbit of `x` under the triangular map is bounded iff the odd part of
  `x` is a Mersenne number or 5 (`tri_classification`), under
  `RamanujanNagell` and the named hypothesis `BugeaudShorey` (2001).
-/

namespace Collatz.Polymaps

/-- The odd part of `n` (with `oddPart 0 = 0`). -/
def oddPart (n : Nat) : Nat :=
  if n ≠ 0 ∧ n % 2 = 0 then oddPart (n / 2) else n
termination_by n
decreasing_by omega

theorem oddPart_zero : oddPart 0 = 0 := by
  rw [oddPart]; simp

theorem oddPart_even {n : Nat} (h : n % 2 = 0) : oddPart (n / 2) = oddPart n := by
  by_cases z : n = 0
  · subst z; simp
  · conv => rhs; rw [oddPart]
    rw [ite_eq_left ⟨z, h⟩]

theorem oddPart_odd {n : Nat} (h : n % 2 = 1) : oddPart n = n := by
  rw [oddPart, ite_eq_right (by omega)]

/-- `n = 2^e * oddPart n`, with `oddPart n` odd when `n > 0`. -/
theorem decomp (n : Nat) (pos : 0 < n) :
    ∃ e, n = 2^e * oddPart n ∧ oddPart n % 2 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n % 2 = 0
    · obtain ⟨e, he, ho⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨e+1, ?_, by rwa [oddPart_even h] at ho⟩
      rw [← oddPart_even h, Nat.pow_succ]
      have : 2^e*2*oddPart (n/2) = 2*(2^e*oddPart (n/2)) := by
        rw [Nat.mul_comm (2^e) 2, Nat.mul_assoc]
      omega
    · exact ⟨0, by rw [oddPart_odd (by omega)]; simp, by rw [oddPart_odd (by omega)]; omega⟩

theorem oddPart_pos {n : Nat} (pos : 0 < n) : 0 < oddPart n := by
  obtain ⟨_, _, ho⟩ := decomp n pos; omega

theorem oddPart_le (n : Nat) : oddPart n ≤ n := by
  rcases Nat.eq_zero_or_pos n with z | pos
  · subst z; rw [oddPart_zero]; exact Nat.le_refl 0
  · obtain ⟨e, he, _⟩ := decomp n pos
    conv => rhs; rw [he]
    exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos e)

/-- Multiplying by an odd number commutes with taking odd parts. -/
theorem oddPart_mul {x : Nat} (hx : x % 2 = 1) (y : Nat) :
    oddPart (x * y) = x * oddPart y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases hy : y % 2 = 0
    · rcases Nat.eq_zero_or_pos y with z | pos
      · subst z; simp [oddPart_zero]
      have e : x * y / 2 = x * (y/2) := by
        rw [show y = 2 * (y/2) by omega, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by decide),
          Nat.mul_div_cancel_left _ (by decide)]
      rw [← oddPart_even hy, ← oddPart_even (show x * y % 2 = 0 by rw [Nat.mul_mod, hy]; simp),
        e, ih _ (by omega)]
    · have : x * y % 2 = 1 := by rw [Nat.mul_mod, hx]; omega
      rw [oddPart_odd this, oddPart_odd (by omega)]

theorem oddPart_eq_one {n : Nat} (pos : 0 < n) (h : oddPart n = 1) : ∃ e, n = 2^e := by
  obtain ⟨e, he, _⟩ := decomp n pos
  exact ⟨e, by rw [he, h, Nat.mul_one]⟩

/-! ## The map and its orbits -/

/-- Halve even inputs; send odd `x` to `x * h x`. -/
def T (h : Nat → Nat) (x : Nat) : Nat := if x % 2 = 0 then x / 2 else x * h x

/-- `orbit h x n` is the n-th iterate of `T h` at `x`. -/
def orbit (h : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => T h (orbit h x n)

/-- The expanding branch never vanishes on odd inputs. -/
def Pos (h : Nat → Nat) : Prop := ∀ x, x % 2 = 1 → 0 < h x

theorem T_even (h : Nat → Nat) {x : Nat} (e : x % 2 = 0) : T h x = x / 2 := by
  rw [T, ite_eq_left e]

theorem T_odd (h : Nat → Nat) {x : Nat} (o : x % 2 = 1) : T h x = x * h x := by
  rw [T, ite_eq_right (show ¬ x % 2 = 0 by omega)]

theorem orbit_add (h : Nat → Nat) (x n m : Nat) :
    orbit h x (n + m) = orbit h (orbit h x n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc, orbit, ih, orbit]

theorem T_pos {h : Nat → Nat} (hp : Pos h) {x : Nat} (pos : 0 < x) : 0 < T h x := by
  unfold T; split
  · omega
  · exact Nat.mul_pos pos (hp x (by omega))

theorem orbit_pos {h : Nat → Nat} (hp : Pos h) {x : Nat} (pos : 0 < x) (n : Nat) :
    0 < orbit h x n := by
  induction n with
  | zero => exact pos
  | succ n ih => exact T_pos hp ih

/-- One step: the odd part of the image of an odd `y` is `y * oddPart (h y)`. -/
theorem oddPart_T_odd (h : Nat → Nat) {y : Nat} (hy : y % 2 = 1) :
    oddPart (T h y) = y * oddPart (h y) := by
  rw [T_odd h hy, oddPart_mul hy]

/-- The chain property: the odd part divides that of the image. -/
theorem chain (h : Nat → Nat) (x : Nat) : oddPart x ∣ oddPart (T h x) := by
  by_cases e : x % 2 = 0
  · rw [T_even h e, oddPart_even e]; exact Nat.dvd_refl _
  · rw [oddPart_T_odd h (by omega), oddPart_odd (by omega)]
    exact Nat.dvd_mul_right _ _

theorem chain_orbit (h : Nat → Nat) (x n m : Nat) (hm : n ≤ m) :
    oddPart (orbit h x n) ∣ oddPart (orbit h x m) := by
  induction m with
  | zero => rw [show n = 0 by omega]; exact Nat.dvd_refl _
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hm with e | lt
    · rw [e]; exact Nat.dvd_refl _
    · exact Nat.dvd_trans (ih (by omega)) (chain h _)

theorem mono {h : Nat → Nat} (hp : Pos h) {x : Nat} (pos : 0 < x) {n m : Nat}
    (hm : n ≤ m) : oddPart (orbit h x n) ≤ oddPart (orbit h x m) :=
  Nat.le_of_dvd (oddPart_pos (orbit_pos hp pos m)) (chain_orbit h x n m hm)

/-- `e` halvings take `2^e * y` to `y`. -/
theorem halvings (h : Nat → Nat) (y e : Nat) : orbit h (2^e * y) e = y := by
  induction e generalizing y with
  | zero => simp [orbit]
  | succ e ih =>
    rw [show e + 1 = 1 + e by omega, orbit_add]
    have : orbit h (2^(1+e) * y) 1 = 2^e * y := by
      show T h (2^(1+e) * y) = 2^e * y
      rw [T_even h (by rw [Nat.pow_add, Nat.mul_assoc, Nat.mul_mod_right]), Nat.pow_add,
        Nat.mul_assoc, Nat.pow_one, Nat.mul_div_cancel_left _ (by decide)]
    rw [this, ih]

/-- Periodic points: an odd `y > 0` with `h y` a power of two returns. -/
theorem returns (h : Nat → Nat) {y e : Nat} (hy : y % 2 = 1) (he : h y = 2^e) :
    orbit h y (1 + e) = y := by
  rw [orbit_add]
  have : orbit h y 1 = 2^e * y := by
    show T h y = 2^e * y
    rw [T_odd h hy, he, Nat.mul_comm]
  rw [this, halvings]

/-- **Cycle classification.** An odd `y` is periodic iff `h y` is a power of 2. -/
theorem periodic_iff {h : Nat → Nat} (hp : Pos h) {y : Nat} (hy : y % 2 = 1) :
    (∃ p, 0 < p ∧ orbit h y p = y) ↔ ∃ e, h y = 2^e := by
  constructor
  · rintro ⟨p, pp, hpy⟩
    have pos : 0 < y := by omega
    have a := chain_orbit h y 1 p (by omega)
    rw [hpy, oddPart_odd hy] at a
    have b : oddPart (orbit h y 1) = y * oddPart (h y) := oddPart_T_odd h hy
    rw [b] at a
    have c := Nat.le_of_dvd pos a
    have d := oddPart_pos (hp y hy)
    have : oddPart (h y) = 1 := by
      rcases Nat.lt_or_ge (oddPart (h y)) 2 with l | g
      · omega
      · have := Nat.mul_le_mul_left y g; omega
    exact oddPart_eq_one (hp y hy) this
  · rintro ⟨e, he⟩
    exact ⟨1 + e, by omega, returns h hy he⟩

/-- A bounded nondecreasing sequence is eventually constant. -/
theorem eventually_const (f : Nat → Nat) (B : Nat) (bd : ∀ n, f n ≤ B)
    (mo : ∀ n m, n ≤ m → f n ≤ f m) : ∃ N, ∀ m, N ≤ m → f m = f N := by
  apply Classical.byContradiction
  intro no
  have grow : ∀ k, ∃ N, k ≤ f N := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih
      apply Classical.byContradiction
      intro none
      apply no
      refine ⟨N, fun m hm => ?_⟩
      have := mo N m hm
      have : ¬ k + 1 ≤ f m := fun c => none ⟨m, c⟩
      omega
  obtain ⟨N, hN⟩ := grow (B + 1)
  have := bd N
  omega

/-- **Dichotomy.** Every orbit from `x > 0` reaches an odd point `y` with
`h y` a power of two (hence is eventually periodic, by `returns`), or tends
to infinity. -/
theorem dichotomy {h : Nat → Nat} (hp : Pos h) {x : Nat} (pos : 0 < x) :
    (∃ n e, orbit h x n % 2 = 1 ∧ h (orbit h x n) = 2^e) ∨
    (∀ B, ∃ N, ∀ m, N ≤ m → B < orbit h x m) := by
  by_cases bdd : ∃ B, ∀ n, oddPart (orbit h x n) ≤ B
  · left
    obtain ⟨B, hB⟩ := bdd
    obtain ⟨N, hN⟩ := eventually_const _ B hB (fun _ _ => mono hp pos)
    have zpos := orbit_pos hp pos N
    obtain ⟨e, he, ho⟩ := decomp _ zpos
    have yN : orbit h x (N + e) = oddPart (orbit h x N) := by
      rw [orbit_add]; conv => lhs; rw [he]
      exact halvings h _ e
    refine ⟨N + e, ?_⟩
    have hy : orbit h x (N + e) % 2 = 1 := by rw [yN]; exact ho
    have step := hN (N + e + 1) (by omega)
    rw [show N + e + 1 = (N + e) + 1 by rfl, orbit, oddPart_T_odd h hy, ← yN] at step
    have ypos : 0 < orbit h x (N + e) := by omega
    have : oddPart (h (orbit h x (N + e))) = 1 :=
      Nat.eq_of_mul_eq_mul_left ypos (by rw [Nat.mul_one]; exact step)
    obtain ⟨f, hf⟩ := oddPart_eq_one (hp _ hy) this
    exact ⟨f, hy, hf⟩
  · right
    intro B
    have : ∃ N, B < oddPart (orbit h x N) := by
      apply Classical.byContradiction
      intro no
      exact bdd ⟨B, fun n => by
        have : ¬ B < oddPart (orbit h x n) := fun c => no ⟨n, c⟩
        omega⟩
    obtain ⟨N, hN⟩ := this
    exact ⟨N, fun m hm => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hN (mono hp pos hm))
      (oddPart_le _)⟩

/-- Reaching a point of the first kind in `dichotomy` makes the orbit
eventually periodic. -/
theorem eventually_periodic {h : Nat → Nat} {x n e : Nat}
    (hy : orbit h x n % 2 = 1) (he : h (orbit h x n) = 2^e) :
    orbit h x (n + (1 + e)) = orbit h x n := by
  rw [orbit_add, returns h hy he]

/-! ## The triangular map `T x = x(x+1)/2` on odd `x` -/

/-- Expanding factor of the triangular map. -/
def tri (x : Nat) : Nat := (x + 1) / 2

theorem tri_pos : Pos tri := fun x hx => by unfold tri; omega

/-- The odd branch is the triangular number `x(x+1)/2`. -/
theorem tri_branch {x : Nat} (hx : x % 2 = 1) : T tri x = x * (x + 1) / 2 := by
  rw [T_odd tri hx, tri, Nat.mul_div_assoc _ (by omega)]

/-- The cycles of the triangular map are exactly the Mersenne numbers. -/
theorem tri_periodic {y : Nat} (hy : y % 2 = 1) :
    (∃ p, 0 < p ∧ orbit tri y p = y) ↔ ∃ e, y + 1 = 2^e := by
  rw [periodic_iff tri_pos hy]
  constructor
  · rintro ⟨e, he⟩; exact ⟨e + 1, by unfold tri at he; rw [Nat.pow_succ]; omega⟩
  · rintro ⟨e, he⟩
    cases e with
    | zero => simp at he; omega
    | succ e => exact ⟨e, by unfold tri; rw [he, Nat.pow_succ]; omega⟩

/-! ## A Ramanujan–Nagell map: `T x = x(x^2+7)/8` on odd `x` -/

/-- The Ramanujan–Nagell theorem (Nagell 1948), a named input. -/
def RamanujanNagell : Prop :=
  ∀ x n : Nat, x^2 + 7 = 2^n → x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 11 ∨ x = 181

/-- Expanding factor of the Ramanujan–Nagell map. -/
def rn (x : Nat) : Nat := (x^2 + 7) / 8

theorem sq_mod_eight {x : Nat} (hx : x % 2 = 1) : (x^2 + 7) % 8 = 0 := by
  have : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by omega
  rw [Nat.pow_two, Nat.add_mod, Nat.mul_mod]
  rcases this with h | h | h | h <;> rw [h]

theorem rn_pos : Pos rn := fun x hx => by
  unfold rn
  have := sq_mod_eight hx
  have : 0 < x * x := Nat.mul_pos (by omega) (by omega)
  rw [Nat.pow_two]; omega

/-- The five cycles (as odd periodic points), under `RamanujanNagell`. -/
theorem rn_periodic (RN : RamanujanNagell) {y : Nat} (hy : y % 2 = 1) :
    (∃ p, 0 < p ∧ orbit rn y p = y) ↔ (y = 1 ∨ y = 3 ∨ y = 5 ∨ y = 11 ∨ y = 181) := by
  rw [periodic_iff rn_pos hy]
  constructor
  · rintro ⟨e, he⟩
    apply RN y (e + 3)
    have := sq_mod_eight hy
    unfold rn at he
    rw [Nat.pow_add]; omega
  · rintro (h | h | h | h | h) <;> subst h
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨4, by decide⟩
    · exact ⟨12, by decide⟩

set_option maxRecDepth 20000 in
theorem small_divisors {d c : Nat} (hc : c = 1 ∨ c = 3 ∨ c = 5 ∨ c = 11 ∨ c = 181)
    (hd : d ∣ c) : d = 1 ∨ d = c := by
  have le : d ≤ 181 := by
    have := Nat.le_of_dvd (by omega) hd; omega
  have m := Nat.mod_eq_zero_of_dvd hd
  rcases hc with h | h | h | h | h <;> subst h
  · exact Or.inl (Nat.eq_one_of_dvd_one hd)
  · exact (by decide : ∀ d < 4, 3 % d = 0 → d = 1 ∨ d = 3) d (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)) m
  · exact (by decide : ∀ d < 6, 5 % d = 0 → d = 1 ∨ d = 5) d (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)) m
  · exact (by decide : ∀ d < 12, 11 % d = 0 → d = 1 ∨ d = 11) d (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)) m
  · exact (by decide : ∀ d < 182, 181 % d = 0 → d = 1 ∨ d = 181) d (by omega) m

/-- **Complete orbit classification** under `RamanujanNagell`: the orbit of
`x > 0` is eventually periodic iff its odd part is 1, 3, 5, 11 or 181;
otherwise it tends to infinity. -/
theorem rn_classification (RN : RamanujanNagell) {x : Nat} (pos : 0 < x) :
    let c := oddPart x
    ((c = 1 ∨ c = 3 ∨ c = 5 ∨ c = 11 ∨ c = 181) →
      ∃ n p, 0 < p ∧ orbit rn x (n + p) = orbit rn x n) ∧
    (¬ (c = 1 ∨ c = 3 ∨ c = 5 ∨ c = 11 ∨ c = 181) →
      ∀ B, ∃ N, ∀ m, N ≤ m → B < orbit rn x m) := by
  intro c
  obtain ⟨e, he, ho⟩ := decomp x pos
  have reach : orbit rn x e = c := by conv => lhs; rw [he]
                                      exact halvings rn _ e
  constructor
  · intro hc
    obtain ⟨p, pp, hpp⟩ := (rn_periodic RN ho).2 hc
    exact ⟨e, p, pp, by rw [orbit_add, reach, hpp]⟩
  · intro hc
    rcases dichotomy rn_pos pos with ⟨n, f, hy, hf⟩ | esc
    · exfalso
      have per := (rn_periodic RN hy).1 ⟨1 + f, by omega, returns rn hy hf⟩
      have dv := chain_orbit rn x 0 n (Nat.zero_le _)
      rw [oddPart_odd hy] at dv
      rcases small_divisors per dv with h1 | h2
      · exact hc (Or.inl h1)
      · exact hc (by rw [show c = orbit rn x n from h2]; exact per)
    · exact esc

/-! ## The basin of the triangular map

Under the named inputs `RamanujanNagell` and `BugeaudShorey`, the orbit of
`x > 0` under `T x = x(x+1)/2` (odd `x`) is eventually periodic iff the odd
part of `x` is a Mersenne number or 5; every other orbit tends to infinity.
-/

/-- Bugeaud–Shorey (J. reine angew. Math. 539, 2001; Le–Soydan survey,
arXiv 2001.09617, Thm 2.1(iv)): for `D = 2^r - 1` with `r ≥ 4` the
equation `x^2 + D = 2^n` has only the solutions `x = 1` and
`x = 2^(r-1) - 1`. Stated with `r = k + 4` and without subtraction. -/
def BugeaudShorey : Prop :=
  ∀ k x n : Nat, x^2 + 2^(k+4) = 2^n + 1 → x = 1 ∨ x + 1 = 2^(k+3)

/-- The two listed solutions do solve the equation (so the hypothesis
is not vacuous in its conclusion). -/
theorem bugeaudShorey_solutions (k : Nat) :
    1^2 + 2^(k+4) = 2^(k+4) + 1 ∧
    (2^(k+3) - 1)^2 + 2^(k+4) = 2^(2*k+6) + 1 := by
  refine ⟨by omega, ?_⟩
  have p : 0 < 2^(k+3) := Nat.two_pow_pos _
  have e1 : 2^(k+4) = 2 * 2^(k+3) := by rw [Nat.pow_succ]; omega
  have e2 : 2^(2*k+6) = 2^(k+3) * 2^(k+3) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e1, e2, Nat.pow_two]
  obtain ⟨a, ha⟩ : ∃ a, 2^(k+3) = a + 1 := ⟨2^(k+3) - 1, by omega⟩
  rw [ha, Nat.add_sub_cancel]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega

/-- `n` is a Mersenne number (including `0 = 2^0 - 1`). -/
def Mersenne (n : Nat) : Prop := ∃ e, n + 1 = 2^e

/-- The algebraic identity behind the reduction: if `d + 1 = P u` and
`d u + 1 = 2^E` then `(2d+1)^2 + 4P = 4P·2^E + 1`. -/
theorem tri_identity {d P u E : Nat} (hd : d + 1 = P * u) (hE : d * u + 1 = 2^E) :
    (2*d+1)^2 + 4*P = 4*P*2^E + 1 := by
  rw [← hE, Nat.pow_two]
  have : 4*P*(d*u+1) = 4*d*(P*u) + 4*P := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d u, ← Nat.mul_assoc, Nat.mul_assoc 4 P u,
      Nat.mul_comm (4*(P*u)) d, ← Nat.mul_assoc d 4, Nat.mul_comm d 4]
  rw [this, ← hd]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  have : 2*d*(2*d) = 4*d*d := by
    rw [Nat.mul_mul_mul_comm, Nat.mul_assoc 4]
  have h2 : 2*d*1 = 2*d := Nat.mul_one _
  omega

/-- **Key step.** If an odd non-Mersenne `d` is mapped to a point with Mersenne
odd part, then `d = 5`. -/
theorem tri_preimage (RN : RamanujanNagell) (BS : BugeaudShorey) {d : Nat}
    (hd : d % 2 = 1) (nm : ¬ Mersenne d) (hm : Mersenne (oddPart (T tri d))) : d = 5 := by
  obtain ⟨E, hE⟩ := hm
  rw [oddPart_T_odd tri hd] at hE
  have tpos : 0 < tri d := tri_pos d hd
  obtain ⟨w, hw, hu⟩ := decomp (tri d) tpos
  have t2 : tri d * 2 = d + 1 := by unfold tri; omega
  have d1 : d + 1 = 2^(w+1) * oddPart (tri d) := by
    rw [Nat.pow_succ, Nat.mul_comm (2^w) 2, Nat.mul_assoc]; omega
  have id := tri_identity d1 hE
  rcases w with _ | w
  · -- 4P = 8: the Ramanujan–Nagell equation
    have : (2*d+1)^2 + 7 = 2^(E+3) := by
      have a : 4 * 2^(0+1) = 8 := by decide
      have b : 2^(E+3) = 8 * 2^E := by rw [Nat.pow_add]; omega
      rw [a] at id; omega
    rcases RN _ _ this with h | h | h | h | h
    · omega
    · exfalso; apply nm; exact ⟨1, by omega⟩
    · omega
    · omega
    · omega
  · -- 4P = 2^(w+4) with w + 4 ≥ 4: Bugeaud–Shorey
    have e : 4 * 2^(w+1+1) = 2^(w+4) := by
      rw [show w + 4 = (w+1+1) + 1 + 1 from rfl, Nat.pow_succ, Nat.pow_succ]; omega
    rw [e, Nat.mul_comm (2^(w+4)), ← Nat.pow_add] at id
    rcases BS w _ _ id with h | h
    · omega
    · exfalso; apply nm
      refine ⟨w+2, ?_⟩
      rw [show w + 3 = (w+2) + 1 by omega, Nat.pow_succ] at h; omega

theorem divisors_five {d : Nat} (hd : d ∣ 5) : d = 1 ∨ d = 5 :=
  (by decide : ∀ d < 6, 5 % d = 0 → d = 1 ∨ d = 5) d
    (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)) (Nat.mod_eq_zero_of_dvd hd)

/-- Any point of the orbit with Mersenne odd part forces the start to have
Mersenne odd part or odd part 5. -/
theorem tri_backward (RN : RamanujanNagell) (BS : BugeaudShorey) {x : Nat} (n : Nat)
    (hm : Mersenne (oddPart (orbit tri x n))) :
    Mersenne (oddPart x) ∨ oddPart x = 5 := by
  induction n with
  | zero => exact Or.inl hm
  | succ n ih =>
    by_cases prev : Mersenne (oddPart (orbit tri x n))
    · exact ih prev
    · rw [orbit] at hm
      by_cases ev : orbit tri x n % 2 = 0
      · rw [T_even tri ev, oddPart_even ev] at hm; exact absurd hm prev
      · have od : orbit tri x n % 2 = 1 := by omega
        rw [oddPart_odd od] at prev
        have five := tri_preimage RN BS od prev hm
        have dv := chain_orbit tri x 0 n (Nat.zero_le _)
        rw [oddPart_odd od, five] at dv
        rcases divisors_five dv with h | h
        · exact Or.inl ⟨1, by simp [orbit] at h; omega⟩
        · exact Or.inr h

/-- **Complete orbit classification of the triangular map** under
`RamanujanNagell` and `BugeaudShorey`: the orbit of `x > 0` is eventually
periodic iff the odd part of `x` is a Mersenne number or 5; otherwise it
tends to infinity. -/
theorem tri_classification (RN : RamanujanNagell) (BS : BugeaudShorey) {x : Nat}
    (pos : 0 < x) :
    let c := oddPart x
    ((Mersenne c ∨ c = 5) → ∃ n p, 0 < p ∧ orbit tri x (n + p) = orbit tri x n) ∧
    (¬ (Mersenne c ∨ c = 5) → ∀ B, ∃ N, ∀ m, N ≤ m → B < orbit tri x m) := by
  intro c
  obtain ⟨e, he, ho⟩ := decomp x pos
  have reach : orbit tri x e = c := by
    conv => lhs; rw [he]
    exact halvings tri _ e
  constructor
  · rintro (hc | hc)
    · obtain ⟨p, pp, hpp⟩ := (tri_periodic ho).2 hc
      exact ⟨e, p, pp, by rw [orbit_add, reach, hpp]⟩
    · -- 5 ↦ 15 = 2^4 - 1
      have : orbit tri c 1 = 15 := by rw [hc]; decide
      obtain ⟨p, pp, hpp⟩ := (tri_periodic (y := 15) (by decide)).2 ⟨4, by decide⟩
      exact ⟨e + 1, p, pp, by rw [orbit_add, orbit_add tri x e 1, reach, this, hpp]⟩
  · intro hc
    rcases dichotomy tri_pos pos with ⟨n, f, hy, hf⟩ | esc
    · exfalso
      have per := (tri_periodic hy).1 ⟨1 + f, by omega, returns tri hy hf⟩
      rw [← oddPart_odd hy] at per
      exact hc (tri_backward RN BS n per)
    · exact esc

end Collatz.Polymaps
