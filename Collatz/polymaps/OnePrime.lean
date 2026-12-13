/-!
# One contraction prime: multiplicative residue maps are decidable

R13 of `Collatz/BACKLOG.md`; the informal argument is in
`Collatz/polymaps/COMPUTABILITY.md`, section "One contraction prime".

The class: `T x = a_r · x / p^(j_r)` for `x % m = r`, with integers
`a_r > 0`, and `p^(j_r)` dividing `a_r · x` on the class (`mulMap`). The
only contraction is by the single number `p`, which we require to be
"prime-like" (`p ∤ a`, `p ∤ b` imply `p ∤ ab`).

Certificate. A **multiplicative recurrence** at `(t, P, λ)` is

    x_(t+P) = λ · x_t,   λ · x_(t+i) ≡ x_(t+i)  (mod m)  for all i < P.

It is checkable from the first `t + P` orbit points. For a map that
commutes with multiplications preserving the class mod `m`
(`Commutes`), it forces `x_(t+nP+i) = λ^n · x_(t+i)` (`recur_pow`). So
`λ = 1` means the orbit is eventually periodic and `λ ≥ 2` means it is
unbounded (`cert_sound`).

Completeness (`cert_complete`): in the one-prime class every orbit has a
certificate. Write `x_t = p^(e_t) · w_t` with `p ∤ w_t`; then `w_t`
divides `w_(t+1)` (`OnePrime`). Take times `g` that are minimal for the
future of `e` ("good" times), and pigeonhole on the class of
`(w mod m, e if e < s, else s + (e − s) mod o)`, where
`p^(s+o) ≡ p^s (mod m)`. Two good times with the same class give a
certificate: either `e` is equal and below `s`, or `e` stays above `s`
in between and grows by a multiple of `o`. This is the deterministic
one-counter argument of the note, without a case split on boundedness.

Result (`decidable_mulMap`): the Bool search `search` over pairs
`(t, P)` with `t, P ≤ n` returns `some b` for some `n`, and every
`some b` it returns is correct: `b = true` iff the orbit is eventually
periodic. An answer `false` comes from a certificate with `λ ≥ 2`, so
the orbit is then unbounded (`recur_pow`): the search also decides
divergence. REACH (R15, `decidable_mulMap_reach`): with a certificate,
`y` is hit iff it is among the first `t + P` points or `y = λ^k · x_(t+i)`
with `k ≤ y`. Soundness (`search_correct`) needs only `Commutes` and
positivity; completeness is where the single prime enters. Collatz itself
is not in the class (its odd branch is affine, not multiplicative), and
Conway's maps, with several primes in the denominators, are where
undecidability starts.
-/

namespace Collatz.Polymaps.OnePrime

/-- Iteration. -/
def iter (T : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter T n (T x)

theorem iter_succ' (T : Nat → Nat) (n x : Nat) :
    iter T (n + 1) x = T (iter T n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (T x)

theorem iter_add (T : Nat → Nat) (a b x : Nat) :
    iter T (a + b) x = iter T b (iter T a x) := by
  induction a generalizing x with
  | zero => simp [iter]
  | succ a ih =>
    rw [Nat.add_right_comm]
    exact ih (T x)

/-- Eventual periodicity of the orbit of `x`. -/
def EvPeriodic (T : Nat → Nat) (x : Nat) : Prop :=
  ∃ t P, 0 < P ∧ iter T (t + P) x = iter T t x

/-- `T` commutes with multiplications that preserve the class mod `m`. -/
def Commutes (T : Nat → Nat) (m : Nat) : Prop :=
  ∀ l y, (l * y) % m = y % m → T (l * y) = l * T y

/-- A multiplicative recurrence of the orbit of `x`. -/
def Cert (T : Nat → Nat) (m x t P l : Nat) : Prop :=
  0 < P ∧ iter T (t + P) x = l * iter T t x ∧
    ∀ i, i < P → (l * iter T (t + i) x) % m = iter T (t + i) x % m

/-! ## Soundness -/

theorem pow_cong (m l y : Nat) (h : (l * y) % m = y % m) :
    ∀ n, (l ^ n * y) % m = y % m
  | 0 => by simp
  | n + 1 => by
    rw [Nat.pow_succ, Nat.mul_comm (l ^ n) l, Nat.mul_assoc, Nat.mul_mod,
      pow_cong m l y h n, ← Nat.mul_mod, h]

theorem recur_pow (T : Nat → Nat) (m x t P l : Nat) (hT : Commutes T m)
    (hc : Cert T m x t P l) :
    ∀ n i, i ≤ P → iter T (t + n * P + i) x = l ^ n * iter T (t + i) x := by
  obtain ⟨_, hP, hr⟩ := hc
  intro n
  induction n with
  | zero => intro i _; simp
  | succ n ih =>
    have base : iter T (t + (n + 1) * P) x = l ^ (n + 1) * iter T t x := by
      have := ih P (Nat.le_refl P)
      rw [show t + (n + 1) * P = t + n * P + P by rw [Nat.succ_mul]; omega,
        this, hP, Nat.pow_succ, Nat.mul_assoc]
    intro i hi
    induction i with
    | zero => simpa using base
    | succ i ihi =>
      have hi' : i < P := by omega
      rw [← Nat.add_assoc, iter_succ', ihi (by omega),
        hT _ _ (pow_cong m l _ (hr i hi') (n + 1)), ← Nat.add_assoc, iter_succ']

theorem iter_pos (T : Nat → Nat) (hpos : ∀ y, 0 < y → 0 < T y) :
    ∀ n x, 0 < x → 0 < iter T n x
  | 0, _, hx => hx
  | n + 1, x, hx => iter_pos T hpos n (T x) (hpos x hx)

theorem periodic_shift (T : Nat → Nat) (x t P : Nat)
    (h : iter T (t + P) x = iter T t x) :
    ∀ k i, iter T (t + k * P + i) x = iter T (t + i) x
  | 0, i => by simp
  | k + 1, i => by
    rw [show t + (k + 1) * P + i = (t + P) + (k * P + i) by rw [Nat.succ_mul]; omega,
      iter_add, h, ← iter_add, ← Nat.add_assoc]
    exact periodic_shift T x t P h k i

/-- A certificate decides the orbit: `λ = 1` gives eventual periodicity,
`λ ≠ 1` gives none (indeed `x_(t+nP) = λ^n x_t` with `λ ≥ 2`). -/
theorem cert_sound (T : Nat → Nat) (m x t P l : Nat) (hT : Commutes T m)
    (hpos : ∀ y, 0 < y → 0 < T y) (hx : 0 < x) (hc : Cert T m x t P l) :
    (l = 1 ↔ EvPeriodic T x) := by
  constructor
  · intro hl
    exact ⟨t, P, hc.1, by rw [hc.2.1, hl, Nat.one_mul]⟩
  · rintro ⟨t1, P1, hP1, hper⟩
    have hy := iter_pos T hpos t x hx
    have hl0 : l ≠ 0 := by
      intro h0
      have := iter_pos T hpos (t + P) x hx
      rw [hc.2.1, h0, Nat.zero_mul] at this
      exact Nat.lt_irrefl 0 this
    refine Classical.byContradiction fun hl1 => ?_
    have hl2 : 1 < l := by omega
    have r := recur_pow T m x t P l hT hc
    have hN : t1 ≤ t + t1 * P := by
      have : t1 ≤ t1 * P := Nat.le_mul_of_pos_right t1 hc.1
      omega
    have h1 := r t1 0 (Nat.zero_le _)
    have h2 := r (t1 + P1) 0 (Nat.zero_le _)
    have hs := periodic_shift T x t1 P1 hper P (t + t1 * P - t1)
    rw [show t1 + P * P1 + (t + t1 * P - t1) = t + (t1 + P1) * P + 0 by
          rw [Nat.add_mul, Nat.mul_comm P P1]; omega,
        show t1 + (t + t1 * P - t1) = t + t1 * P + 0 by omega, h1, h2] at hs
    simp only [Nat.add_zero] at hs
    have hlt : l ^ t1 < l ^ (t1 + P1) := Nat.pow_lt_pow_right hl2 (by omega)
    have := Nat.mul_lt_mul_of_pos_right hlt hy
    omega

/-! ## The search -/

/-- Check a certificate at `(t, P)`; on success report whether `λ = 1`. -/
def certAt (T : Nat → Nat) (m x t P : Nat) : Option Bool :=
  if (decide (0 < P) && decide (0 < iter T t x) &&
      iter T (t + P) x % iter T t x == 0 &&
      (List.range P).all fun i =>
        (iter T (t + P) x / iter T t x * iter T (t + i) x) % m == iter T (t + i) x % m)
  then some (iter T (t + P) x / iter T t x == 1) else none

/-- Search all `(t, P)` with `t, P ≤ n`. -/
def search (T : Nat → Nat) (m x n : Nat) : Option Bool :=
  (List.range (n + 1)).findSome? fun t =>
    (List.range (n + 1)).findSome? fun P => certAt T m x t P

theorem certAt_sound (T : Nat → Nat) (m x t P : Nat) (b : Bool)
    (h : certAt T m x t P = some b) :
    Cert T m x t P (iter T (t + P) x / iter T t x) ∧
      b = (iter T (t + P) x / iter T t x == 1) := by
  unfold certAt at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.mem_range] at hc
    obtain ⟨⟨⟨hP, hy⟩, hz⟩, hall⟩ := hc
    refine ⟨⟨hP, ?_, hall⟩, (Option.some.inj h).symm⟩
    exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hz)).symm
  · cases h

theorem certAt_complete (T : Nat → Nat) (m x t P l : Nat) (hc : Cert T m x t P l)
    (hy : 0 < iter T t x) : certAt T m x t P ≠ none := by
  obtain ⟨hP, hz, hall⟩ := hc
  unfold certAt
  rw [hz, Nat.mul_div_cancel _ hy]
  have hall' : ((List.range P).all fun i =>
      (l * iter T (t + i) x) % m == iter T (t + i) x % m) = true := by
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    exact hall
  simp [hP, hy, hall', Nat.mul_mod_left]

theorem search_sound (T : Nat → Nat) (m x n : Nat) (b : Bool)
    (h : search T m x n = some b) : ∃ t P l, Cert T m x t P l ∧ b = (l == 1) := by
  obtain ⟨t, _, ht⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨P, _, hP⟩ := List.exists_of_findSome?_eq_some ht
  obtain ⟨hc, hb⟩ := certAt_sound T m x t P b hP
  exact ⟨t, P, _, hc, hb⟩

theorem search_complete (T : Nat → Nat) (m x t P l : Nat) (hc : Cert T m x t P l)
    (hy : 0 < iter T t x) : search T m x (t + P) ≠ none := by
  intro h
  unfold search at h
  rw [List.findSome?_eq_none_iff] at h
  have h1 := h t (List.mem_range.2 (by omega))
  rw [List.findSome?_eq_none_iff] at h1
  exact certAt_complete T m x t P l hc hy (h1 P (List.mem_range.2 (by omega)))

/-- Every answer of the search is correct, for any commuting positive map. -/
theorem search_correct (T : Nat → Nat) (m x n : Nat) (b : Bool) (hT : Commutes T m)
    (hpos : ∀ y, 0 < y → 0 < T y) (hx : 0 < x) (h : search T m x n = some b) :
    (b = true ↔ EvPeriodic T x) := by
  obtain ⟨t, P, l, hc, rfl⟩ := search_sound T m x n b h
  rw [← cert_sound T m x t P l hT hpos hx hc, beq_iff_eq]

/-! ## Reachability -/

/-- The orbit of `x` hits `y`. -/
def Reaches (T : Nat → Nat) (x y : Nat) : Prop := ∃ n, iter T n x = y

/-- Search for a certificate and return its data. -/
def findCert (T : Nat → Nat) (m x n : Nat) : Option (Nat × Nat × Nat) :=
  (List.range (n + 1)).findSome? fun t =>
    (List.range (n + 1)).findSome? fun P =>
      (certAt T m x t P).map fun _ => (t, P, iter T (t + P) x / iter T t x)

/-- Given a certificate `(t, P, λ)`: `y` is among the first `t + P` points,
or `y = λ^k · x_(t+i)` with `k ≤ y` and `i < P`. -/
def reachCert (T : Nat → Nat) (x y t P l : Nat) : Bool :=
  (List.range (t + P)).any (fun i => iter T i x == y) ||
    (List.range (y + 1)).any fun k => (List.range P).any fun i => l ^ k * iter T (t + i) x == y

/-- REACH: `none` until the search finds a certificate. -/
def reach (T : Nat → Nat) (m x y n : Nat) : Option Bool :=
  (findCert T m x n).map fun c => reachCert T x y c.1 c.2.1 c.2.2

theorem findCert_sound (T : Nat → Nat) (m x n t P l : Nat)
    (h : findCert T m x n = some (t, P, l)) : Cert T m x t P l := by
  obtain ⟨t', _, ht⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨P', _, hP⟩ := List.exists_of_findSome?_eq_some ht
  cases hb : certAt T m x t' P' with
  | none => rw [hb] at hP; cases hP
  | some b =>
    rw [hb] at hP
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hP
    obtain ⟨rfl, rfl, rfl⟩ := hP
    exact (certAt_sound T m x t' P' b hb).1

theorem findCert_complete (T : Nat → Nat) (m x t P l : Nat) (hc : Cert T m x t P l)
    (hy : 0 < iter T t x) : findCert T m x (t + P) ≠ none := by
  intro h
  unfold findCert at h
  rw [List.findSome?_eq_none_iff] at h
  have h1 := h t (List.mem_range.2 (by omega))
  rw [List.findSome?_eq_none_iff] at h1
  have h2 := h1 P (List.mem_range.2 (by omega))
  cases hb : certAt T m x t P with
  | none => exact certAt_complete T m x t P l hc hy hb
  | some b => rw [hb] at h2; cases h2

theorem reachCert_correct (T : Nat → Nat) (m x y t P l : Nat) (hT : Commutes T m)
    (hpos : ∀ y, 0 < y → 0 < T y) (hx : 0 < x) (hc : Cert T m x t P l) :
    (reachCert T x y t P l = true ↔ Reaches T x y) := by
  have r := recur_pow T m x t P l hT hc
  unfold reachCert
  simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro (⟨i, _, hi⟩ | ⟨k, _, i, hi, he⟩)
    · exact ⟨i, hi⟩
    · exact ⟨t + k * P + i, by rw [r k i (by omega), he]⟩
  · rintro ⟨N, rfl⟩
    by_cases hN : N < t + P
    · exact Or.inl ⟨N, hN, rfl⟩
    · right
      have hP := hc.1
      have hdm := Nat.div_add_mod (N - t) P
      have hN' : N = t + (N - t) / P * P + (N - t) % P := by
        rw [Nat.mul_comm]; omega
      have hi : (N - t) % P < P := Nat.mod_lt _ hP
      have he := r ((N - t) / P) ((N - t) % P) (by omega)
      rw [← hN'] at he
      have hy0 := iter_pos T hpos (t + (N - t) % P) x hx
      have hl0 : l ≠ 0 := by
        intro h0
        have := iter_pos T hpos (t + P) x hx
        rw [hc.2.1, h0, Nat.zero_mul] at this
        exact Nat.lt_irrefl 0 this
      by_cases hl1 : l = 1
      · refine ⟨0, by omega, (N - t) % P, hi, ?_⟩
        simp [he, hl1]
      · refine ⟨(N - t) / P, ?_, (N - t) % P, hi, he.symm⟩
        have h2 : 2 ^ ((N - t) / P) ≤ l ^ ((N - t) / P) :=
          Nat.pow_le_pow_left (by omega) _
        have h3 : (N - t) / P < 2 ^ ((N - t) / P) := Nat.lt_two_pow_self
        have h4 : l ^ ((N - t) / P) ≤ l ^ ((N - t) / P) * iter T (t + (N - t) % P) x :=
          Nat.le_mul_of_pos_right _ hy0
        rw [he]
        omega

/-- Every answer of the REACH search is correct, for any commuting positive map. -/
theorem reach_correct (T : Nat → Nat) (m x y n : Nat) (b : Bool) (hT : Commutes T m)
    (hpos : ∀ y, 0 < y → 0 < T y) (hx : 0 < x) (h : reach T m x y n = some b) :
    (b = true ↔ Reaches T x y) := by
  unfold reach at h
  cases hf : findCert T m x n with
  | none => rw [hf] at h; cases h
  | some c =>
    obtain ⟨t, P, l⟩ := c
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    exact reachCert_correct T m x y t P l hT hpos hx (findCert_sound T m x n t P l hf)

/-! ## Completeness: the one-counter argument -/

/-- Pigeonhole: `K + 1` values below `K` contain a repetition. -/
theorem pigeon : ∀ (K : Nat) (f : Nat → Nat), (∀ n, n ≤ K → f n < K) →
    ∃ i j, i < j ∧ j ≤ K ∧ f i = f j
  | 0, f, h => absurd (h 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
  | K + 1, f, h => by
    by_cases hK : ∃ i, i ≤ K ∧ f i = f (K + 1)
    · obtain ⟨i, hi, he⟩ := hK
      exact ⟨i, K + 1, by omega, Nat.le_refl _, he⟩
    · have hK' : ∀ i, i ≤ K → f i ≠ f (K + 1) := fun i hi he => hK ⟨i, hi, he⟩
      let g : Nat → Nat := fun n => if f n = K then f (K + 1) else f n
      have hg : ∀ n, n ≤ K → g n < K := by
        intro n hn
        have h1 := h n (by omega)
        have h2 := h (K + 1) (Nat.le_refl _)
        have h3 := hK' n hn
        simp only [g]
        split
        · rename_i hfn
          omega
        · omega
      obtain ⟨i, j, hij, hj, he⟩ := pigeon K g hg
      simp only [g] at he
      by_cases hi : f i = K <;> by_cases hj' : f j = K <;> simp only [hi, hj', ite_true,
        ite_false] at he
      · exact ⟨i, j, hij, by omega, by omega⟩
      · exact ⟨j, K + 1, by omega, Nat.le_refl _, he.symm⟩
      · exact ⟨i, K + 1, by omega, Nat.le_refl _, he⟩
      · exact ⟨i, j, hij, by omega, he⟩

/-- A minimum of `e` on the future of `t0`. -/
theorem exists_min (e : Nat → Nat) (t0 : Nat) :
    ∃ t, t0 ≤ t ∧ ∀ u, t0 ≤ u → e t ≤ e u := by
  have key : ∀ v, (∃ t, t0 ≤ t ∧ e t ≤ v) → ∃ t, t0 ≤ t ∧ ∀ u, t0 ≤ u → e t ≤ e u := by
    intro v
    induction v with
    | zero =>
      rintro ⟨t, ht, h0⟩
      exact ⟨t, ht, fun u _ => by omega⟩
    | succ v ih =>
      rintro ⟨t, ht, hv⟩
      by_cases hlow : ∃ t', t0 ≤ t' ∧ e t' ≤ v
      · exact ih hlow
      · refine ⟨t, ht, fun u hu => ?_⟩
        have : ¬ e u ≤ v := fun h => hlow ⟨u, hu, h⟩
        omega
  exact key (e t0) ⟨t0, Nat.le_refl _, Nat.le_refl _⟩

/-- Good times: strictly increasing, each a minimum of `e` on its future. -/
theorem good_times (e : Nat → Nat) :
    ∃ g : Nat → Nat, (∀ i j, i < j → g i < g j) ∧ ∀ i u, g i ≤ u → e (g i) ≤ e u := by
  obtain ⟨gf, hgf⟩ := Classical.axiomOfChoice (fun t0 => exists_min e t0)
  let g : Nat → Nat := fun n => Nat.rec (gf 0) (fun _ a => gf (a + 1)) n
  have hstep : ∀ n, g n < g (n + 1) := fun n => by
    show g n < gf (g n + 1)
    have := (hgf (g n + 1)).1
    omega
  have hmono : ∀ i k, g i < g (i + k + 1) := by
    intro i k
    induction k with
    | zero => exact hstep i
    | succ k ih =>
      exact Nat.lt_trans ih (by rw [show i + (k + 1) + 1 = (i + k + 1) + 1 by omega]; exact hstep (i + k + 1))
  refine ⟨g, fun i j hij => ?_, fun i u hu => ?_⟩
  · have := hmono i (j - i - 1)
    rwa [show i + (j - i - 1) + 1 = j by omega] at this
  · cases i with
    | zero => exact (hgf 0).2 u (Nat.zero_le _)
    | succ i =>
      have hg : g (i + 1) = gf (g i + 1) := rfl
      rw [hg] at hu ⊢
      exact (hgf (g i + 1)).2 u (Nat.le_trans (hgf (g i + 1)).1 hu)

theorem pow_period (p m s o : Nat) (hso : p ^ (s + o) % m = p ^ s % m) :
    ∀ k e, s ≤ e → p ^ (e + o * k) % m = p ^ e % m := by
  intro k
  induction k with
  | zero => intro e _; simp
  | succ k ih =>
    intro e he
    have h1 : p ^ (e + o * (k + 1)) = p ^ (e + o * k - s) * p ^ (s + o) := by
      rw [← Nat.pow_add]; congr 1; rw [Nat.mul_succ]; omega
    have h2 : p ^ (e + o * k) = p ^ (e + o * k - s) * p ^ s := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [h1, Nat.mul_mod, hso, ← Nat.mul_mod, ← h2]
    exact ih e he

theorem chain_dvd (W : Nat → Nat) (hd : ∀ t, W t ∣ W (t + 1)) :
    ∀ t k, W t ∣ W (t + k)
  | _, 0 => Nat.dvd_refl _
  | t, k + 1 => Nat.dvd_trans (chain_dvd W hd t k) (hd (t + k))

/-- The class used for pigeonholing: `e` itself below `s`, `e mod o` above. -/
def ep (s o e : Nat) : Nat := if e < s then e else s + (e - s) % o

theorem mod_congr {m a a' b b' : Nat} (h1 : a % m = a' % m) (h2 : b % m = b' % m) :
    (a * b) % m = (a' * b') % m := by
  rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]

/-- Two good times in the same class give a certificate. -/
theorem cert_of_pair (T : Nat → Nat) (p m s o x : Nat)
    (hso : p ^ (s + o) % m = p ^ s % m) (E W : Nat → Nat)
    (hx : ∀ t, iter T t x = p ^ E t * W t) (hd : ∀ t, W t ∣ W (t + 1))
    (t t' : Nat) (htt : t < t') (hgt : ∀ u, t ≤ u → E t ≤ E u)
    (hW : W t % m = W t' % m) (hE : ep s o (E t) = ep s o (E t')) :
    ∃ l, Cert T m x t (t' - t) l := by
  have hle : E t ≤ E t' := hgt t' (by omega)
  obtain ⟨c, hc⟩ : W t ∣ W t' := by
    have := chain_dvd W hd t (t' - t)
    rwa [show t + (t' - t) = t' by omega] at this
  have hpow : ∀ u, t ≤ u → p ^ (E t' - E t + E u) % m = p ^ E u % m := by
    intro u hu
    unfold ep at hE
    by_cases h1 : E t < s
    · have : E t' = E t := by
        by_cases h2 : E t' < s
        · simp only [h1, h2, ite_true] at hE; omega
        · simp only [h1, h2, ite_true, ite_false] at hE; omega
      rw [this, Nat.sub_self, Nat.zero_add]
    · have h2 : ¬ E t' < s := by omega
      simp only [h1, h2, ite_false] at hE
      have hm0 := Nat.sub_mod_eq_zero_of_mod_eq (Nat.add_left_cancel hE).symm
      rw [show E t' - s - (E t - s) = E t' - E t by omega] at hm0
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hm0
      rw [hk, Nat.add_comm]
      exact pow_period p m s o hso k (E u) (by have := hgt u hu; omega)
  have hsplit : p ^ E t' = p ^ (E t' - E t) * p ^ E t := by
    rw [← Nat.pow_add]; congr 1; omega
  refine ⟨p ^ (E t' - E t) * c, by omega, ?_, ?_⟩
  · rw [show t + (t' - t) = t' by omega, hx, hx, hc, hsplit]
    ac_rfl
  · intro i hi
    rw [hx]
    obtain ⟨σ, hσ⟩ := chain_dvd W hd t i
    rw [hσ]
    have hre : p ^ (E t' - E t) * c * (p ^ E (t + i) * (W t * σ)) =
        p ^ (E t' - E t + E (t + i)) * (W t' * σ) := by
      rw [Nat.pow_add, hc]
      ac_rfl
    rw [hre]
    exact mod_congr (hpow (t + i) (by omega)) (mod_congr hW.symm rfl)

/-- Completeness, abstractly: an orbit `x_t = p^(E t) · W t` with a divisor
chain `W` has a multiplicative recurrence. -/
theorem cert_complete (T : Nat → Nat) (p m s o x : Nat) (hm : 0 < m) (ho : 0 < o)
    (hso : p ^ (s + o) % m = p ^ s % m) (E W : Nat → Nat)
    (hx : ∀ t, iter T t x = p ^ E t * W t) (hd : ∀ t, W t ∣ W (t + 1)) :
    ∃ t P l, Cert T m x t P l := by
  obtain ⟨g, hg, hgood⟩ := good_times E
  have hep : ∀ e, ep s o e < s + o := fun e => by
    unfold ep; split
    · omega
    · have := Nat.mod_lt (e - s) ho; omega
  let cls : Nat → Nat := fun n => ep s o (E (g n)) + (W (g n) % m) * (s + o)
  have hcls : ∀ n, n ≤ m * (s + o) → cls n < m * (s + o) := by
    intro n _
    have h1 := hep (E (g n))
    have h2 : W (g n) % m + 1 ≤ m := Nat.mod_lt _ hm
    have h3 := Nat.mul_le_mul_right (s + o) h2
    rw [Nat.succ_mul] at h3
    show ep s o (E (g n)) + (W (g n) % m) * (s + o) < m * (s + o)
    omega
  obtain ⟨i, j, hij, _, he⟩ := pigeon _ cls hcls
  have hso0 : 0 < s + o := by omega
  have hW : W (g i) % m = W (g j) % m := by
    have := congrArg (· / (s + o)) he
    simp only [cls, Nat.add_mul_div_right _ _ hso0, Nat.div_eq_of_lt (hep _),
      Nat.zero_add] at this
    exact this
  have hE : ep s o (E (g i)) = ep s o (E (g j)) := by
    have := congrArg (· % (s + o)) he
    simp only [cls, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hep _)] at this
    exact this
  obtain ⟨l, hc⟩ := cert_of_pair T p m s o x hso E W hx hd (g i) (g j) (hg i j hij)
    (hgood i) hW hE
  exact ⟨g i, g j - g i, l, hc⟩

/-! ## The one-prime multiplicative class -/

/-- `T x = a_r · x / p^(j_r)` for `r = x % m`. -/
def mulMap (p m : Nat) (a j : Nat → Nat) (x : Nat) : Nat :=
  a (x % m) * x / p ^ j (x % m)

/-- Decomposition `x = p^e · w` with `p ∤ w`. -/
theorem decomp (p : Nat) (hp : 2 ≤ p) :
    ∀ n x, x ≤ n → 0 < x → ∃ e w, 0 < w ∧ w % p ≠ 0 ∧ x = p ^ e * w
  | 0, _, h, hx => absurd hx (by omega)
  | n + 1, x, h, hx => by
    by_cases hd : x % p = 0
    · have hx' : x = p * (x / p) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm
      have hq : 0 < x / p := Nat.div_pos (Nat.le_of_dvd hx (Nat.dvd_of_mod_eq_zero hd)) (by omega)
      have hlt : x / p < x := Nat.div_lt_self hx (by omega)
      obtain ⟨e, w, hw, hwp, he⟩ := decomp p hp n (x / p) (by omega) hq
      refine ⟨e + 1, w, hw, hwp, ?_⟩
      rw [hx', he, Nat.pow_succ]
      ac_rfl
    · exact ⟨0, x, hx, hd, by simp⟩

section Class

variable (p m : Nat) (a j : Nat → Nat) (hp : 2 ≤ p)
  (hprime : ∀ u v, u % p ≠ 0 → v % p ≠ 0 → (u * v) % p ≠ 0)
  (hm : 0 < m) (ha : ∀ r, 0 < a r) (hdef : ∀ x, p ^ j (x % m) ∣ a (x % m) * x)

include hdef in
theorem mulMap_commutes : Commutes (mulMap p m a j) m := by
  intro l y h
  unfold mulMap
  rw [h, Nat.mul_left_comm, Nat.mul_div_assoc _ (hdef y)]

include hp ha hdef in
theorem mulMap_pos : ∀ y, 0 < y → 0 < mulMap p m a j y := by
  intro y hy
  unfold mulMap
  exact Nat.div_pos (Nat.le_of_dvd (Nat.mul_pos (ha _) hy) (hdef y))
    (Nat.pow_pos (by omega))

include hp hprime ha hdef in
theorem mulMap_step (e w : Nat) (hwp : w % p ≠ 0) :
    ∃ e' c, 0 < c ∧ (c * w) % p ≠ 0 ∧ mulMap p m a j (p ^ e * w) = p ^ e' * (c * w) := by
  unfold mulMap
  generalize hr : (p ^ e * w) % m = r
  obtain ⟨α, b, hb, hbp, hab⟩ := decomp p hp (a r) (a r) (Nat.le_refl _) (ha r)
  have hq := hprime b w hbp hwp
  have hprod : a r * (p ^ e * w) = p ^ (α + e) * (b * w) := by
    rw [hab, Nat.pow_add]; ac_rfl
  have hdv := hdef (p ^ e * w)
  rw [hr, hprod] at hdv
  have hjle : j r ≤ α + e := by
    refine Classical.byContradiction fun hlt => hq ?_
    have h1 : p ^ (α + e) * p ∣ p ^ (α + e) * (b * w) := by
      rw [← Nat.pow_succ]
      exact Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) hdv
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by omega)) h1)
  refine ⟨α + e - j r, b, Nat.pos_of_ne_zero (fun h0 => hbp (by simp [h0])), hq, ?_⟩
  rw [hprod, show p ^ (α + e) = p ^ j r * p ^ (α + e - j r) by
    rw [← Nat.pow_add]; congr 1; omega, Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]

include hp hprime ha hdef in
/-- The orbit splits as `p^(E t) · W t` with `W` a divisor chain. -/
theorem mulMap_chain (x : Nat) (hx : 0 < x) :
    ∃ E W : Nat → Nat, (∀ t, iter (mulMap p m a j) t x = p ^ E t * W t) ∧
      ∀ t, W t ∣ W (t + 1) := by
  obtain ⟨e0, w0, hw0, hwp0, hx0⟩ := decomp p hp x x (Nat.le_refl _) hx
  have hs : ∀ q : Nat × Nat, ∃ q' : Nat × Nat, (0 < q.2 ∧ q.2 % p ≠ 0) →
      (0 < q'.2 ∧ q'.2 % p ≠ 0 ∧ q.2 ∣ q'.2 ∧
        mulMap p m a j (p ^ q.1 * q.2) = p ^ q'.1 * q'.2) := by
    intro q
    by_cases hq : 0 < q.2 ∧ q.2 % p ≠ 0
    · obtain ⟨e', c, hc, hcw, hT⟩ :=
        mulMap_step p m a j hp hprime ha hdef q.1 q.2 hq.2
      exact ⟨(e', c * q.2), fun _ => ⟨Nat.mul_pos hc hq.1, hcw, Nat.dvd_mul_left _ _, hT⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hq⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hs
  let sq : Nat → Nat × Nat := fun n => Nat.rec (e0, w0) (fun _ q => f q) n
  have inv : ∀ n, 0 < (sq n).2 ∧ (sq n).2 % p ≠ 0 ∧
      iter (mulMap p m a j) n x = p ^ (sq n).1 * (sq n).2 := by
    intro n
    induction n with
    | zero => exact ⟨hw0, hwp0, hx0⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨k1, k2, _, k4⟩ := hf (sq n) ⟨h1, h2⟩
      exact ⟨k1, k2, by rw [iter_succ', h3, k4]⟩
  refine ⟨fun n => (sq n).1, fun n => (sq n).2, fun n => (inv n).2.2, fun n => ?_⟩
  obtain ⟨h1, h2, _⟩ := inv n
  exact (hf (sq n) ⟨h1, h2⟩).2.2.1

include hp hprime hm ha hdef in
/-- **R13.** For the one-prime multiplicative class the search terminates
on every positive start, and its answers are correct. -/
theorem decidable_mulMap (x : Nat) (hx : 0 < x) :
    (∃ n, search (mulMap p m a j) m x n ≠ none) ∧
      ∀ n b, search (mulMap p m a j) m x n = some b →
        (b = true ↔ EvPeriodic (mulMap p m a j) x) := by
  have hpos := mulMap_pos p m a j hp ha hdef
  refine ⟨?_, fun n b h =>
    search_correct _ m x n b (mulMap_commutes p m a j hdef) hpos hx h⟩
  obtain ⟨s', j', hsj, _, hpow⟩ :=
    pigeon m (fun n => p ^ n % m) (fun n _ => Nat.mod_lt _ hm)
  have hso : p ^ (s' + (j' - s')) % m = p ^ s' % m := by
    rw [show s' + (j' - s') = j' by omega]; exact hpow.symm
  obtain ⟨E, W, hEW, hd⟩ := mulMap_chain p m a j hp hprime ha hdef x hx
  obtain ⟨t, P, l, hc⟩ :=
    cert_complete _ p m s' (j' - s') x hm (by omega) hso E W hEW hd
  exact ⟨t + P, search_complete _ m x t P l hc (iter_pos _ hpos t x hx)⟩

include hp hprime hm ha hdef in
/-- **R15.** REACH in the same class: the search terminates on every
positive start, and its answers are correct. -/
theorem decidable_mulMap_reach (x y : Nat) (hx : 0 < x) :
    (∃ n, reach (mulMap p m a j) m x y n ≠ none) ∧
      ∀ n b, reach (mulMap p m a j) m x y n = some b →
        (b = true ↔ Reaches (mulMap p m a j) x y) := by
  have hpos := mulMap_pos p m a j hp ha hdef
  refine ⟨?_, fun n b h =>
    reach_correct _ m x y n b (mulMap_commutes p m a j hdef) hpos hx h⟩
  obtain ⟨s', j', hsj, _, hpow⟩ :=
    pigeon m (fun n => p ^ n % m) (fun n _ => Nat.mod_lt _ hm)
  have hso : p ^ (s' + (j' - s')) % m = p ^ s' % m := by
    rw [show s' + (j' - s') = j' by omega]; exact hpow.symm
  obtain ⟨E, W, hEW, hd⟩ := mulMap_chain p m a j hp hprime ha hdef x hx
  obtain ⟨t, P, l, hc⟩ :=
    cert_complete _ p m s' (j' - s') x hm (by omega) hso E W hEW hd
  refine ⟨t + P, fun h => findCert_complete _ m x t P l hc (iter_pos _ hpos t x hx) ?_⟩
  unfold reach at h
  cases hf : findCert (mulMap p m a j) m x (t + P) with
  | none => rfl
  | some c => rw [hf] at h; cases h

end Class

theorem prime_two (u v : Nat) (hu : u % 2 ≠ 0) (hv : v % 2 ≠ 0) : (u * v) % 2 ≠ 0 := by
  rw [Nat.mul_mod, show u % 2 = 1 by omega, show v % 2 = 1 by omega]
  decide

/-- `x/2` on evens, `3x` on odds: odd orbits grow (`λ = 3`). -/
example : search (mulMap 2 2 (fun r => if r = 0 then 1 else 3)
    (fun r => if r = 0 then 1 else 0)) 2 6 2 = some false := by decide

/-- In the `3x` example the orbit of `6` reaches `81` but not `30`. -/
example : reach (mulMap 2 2 (fun r => if r = 0 then 1 else 3)
    (fun r => if r = 0 then 1 else 0)) 2 6 81 2 = some true := by decide

example : reach (mulMap 2 2 (fun r => if r = 0 then 1 else 3)
    (fun r => if r = 0 then 1 else 0)) 2 6 30 2 = some false := by decide

/-- `x/2` on evens, `2x` on odds: every orbit is eventually periodic. -/
example : search (mulMap 2 2 (fun r => if r = 0 then 1 else 2)
    (fun r => if r = 0 then 1 else 0)) 2 12 3 = some true := by decide

end Collatz.Polymaps.OnePrime
