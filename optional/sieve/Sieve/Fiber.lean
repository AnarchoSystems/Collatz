import Mathlib
import Collatz.Fiber

/-! The finite core of Lagarias's cycle count (Acta Arith. 56 (1990),
Thm 3.3) combined with high normalized minima and a prescribed prefix.
Group the words of length t and weight a extending a prefix u by their
reduced denominator b = D/gcd(D,C). One b receives at least a 1/τ(D)
share. Distinct words give distinct starts, and the starts lie on at
least #W/(t·τ(D)) distinct cycles. -/
namespace Collatz.SieveProof
open Finset Family

/-- The orbit of x under T_b through t steps, as a set. -/
def orbit (b t x : ℕ) : Finset ℕ := (range t).image (runB b x)

lemma orbit_full {b t x : ℕ} (tp : 0 < t) (r : runB b x t = x) (k : ℕ) :
    runB b x k ∈ orbit b t x := by
  rw [orbit, mem_image]
  refine ⟨k % t, mem_range.2 (Nat.mod_lt _ tp), ?_⟩
  have := Pump.laps r (k / t) (k % t)
  rw [Nat.mul_comm, Nat.div_add_mod] at this
  exact this.symm

/-- Words extending u of length t and weight a, indexed by the free suffix. -/
def words (u : List Bool) (t a : ℕ) : Finset (Fin (t - u.length) → Bool) :=
  univ.filter (fun ε => count (u ++ List.ofFn ε) = a)

/-- **Fiber count with high minima and prefix.** Let 2^t = 3^a + D with D
odd, a > 0 and (3L+1)D ≤ 3^a. Then some b ∣ D carries a set X of starts with
#W ≤ τ(D)·#X, where W is the set of words of length t and weight a
extending u. Each start lies on a primitive T_b cycle of length t whose
word begins with u and whose values all exceed L·b. These cycles are
pairwise distinct as orbits, and #W ≤ t·τ(D)·(number of cycles). -/
theorem fiber_count (t a L : ℕ) (u : List Bool) (hu : u.length ≤ t) (D : ℕ)
    (eD : 2^t = 3^a + D) (oD : D % 2 = 1) (pa : 0 < a) (high : (3*L+1)*D ≤ 3^a) :
    ∃ b, b ∣ D ∧ b % 2 = 1 ∧ ∃ X : Finset ℕ,
      (#(words u t a) : ℚ) ≤ D.divisors.card * #X ∧
      (#(words u t a) : ℚ) ≤ t * D.divisors.card * #(X.image (orbit b t)) ∧
      ∀ x ∈ X, x.Coprime b ∧ (∃ tail : List Bool, trace b x (u ++ tail) x ∧
        (u ++ tail).length = t) ∧ (∀ k, L*b < runB b x k) ∧ ∀ k, runB b x k ∈ orbit b t x := by
  classical
  have tp : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; have := Nat.one_le_two_pow (n := a); simp at eD
      have : 1 < 3^a := Nat.one_lt_pow pa.ne' (by norm_num)
      omega
    · exact h
  have D0 : D ≠ 0 := by omega
  let wd : (Fin (t - u.length) → Bool) → List Bool := fun ε => u ++ List.ofFn ε
  have len (ε : Fin (t - u.length) → Bool) : (wd ε).length = t := by simp [wd]; omega
  let bf : (Fin (t - u.length) → Bool) → ℕ := fun ε => D / Nat.gcd D (Family.correction (wd ε))
  let xf : (Fin (t - u.length) → Bool) → ℕ := fun ε => Family.correction (wd ε) / Nat.gcd D (Family.correction (wd ε))
  have spec : ∀ ε ∈ words u t a, bf ε ∣ D ∧ bf ε % 2 = 1 ∧ (xf ε).Coprime (bf ε) ∧
      trace (bf ε) (xf ε) (wd ε) (xf ε) ∧ runB (bf ε) (xf ε) t = xf ε ∧
      ∀ k, L * bf ε < runB (bf ε) (xf ε) k := by
    intro ε hε
    have ca : count (wd ε) = a := (mem_filter.1 hε).2
    have e : 2^(wd ε).length = 3^count (wd ε) + D := by rw [len, ca]; exact eD
    obtain ⟨h1, h2, _, h4, h5, h6, h7⟩ := Fiber.realize_reduced (L := L) (wd ε) e oD
    refine ⟨h1, h2, h4, h5, len ε ▸ h6, h7 (by omega) (by rw [ca]; exact high)⟩
  -- pigeonhole over the divisors of D
  have maps : ∀ ε ∈ words u t a, bf ε ∈ D.divisors := fun ε h =>
    Nat.mem_divisors.2 ⟨(spec ε h).1, D0⟩
  have ne : D.divisors.Nonempty := ⟨1, Nat.mem_divisors.2 ⟨one_dvd _, D0⟩⟩
  have hb : (#D.divisors) • ((#(words u t a) : ℚ) / #D.divisors) ≤ #(words u t a) := by
    rw [nsmul_eq_mul, mul_div_cancel₀]
    exact_mod_cast (card_pos.2 ne).ne'
  obtain ⟨b, hbD, hF⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to maps ne hb
  set F := (words u t a).filter (fun ε => bf ε = b) with hFdef
  have Fspec : ∀ ε ∈ F, ε ∈ words u t a ∧ bf ε = b := fun ε h => mem_filter.1 h
  have bD : b ∣ D := (Nat.mem_divisors.1 hbD).1
  have ob : b % 2 = 1 := by
    obtain ⟨c, hc⟩ := bD
    rcases Nat.mod_two_eq_zero_or_one b with e | e
    · have : D % 2 = 0 := by rw [hc, Nat.mul_mod, e]; simp
      omega
    · exact e
  have inj : Set.InjOn xf F := by
    intro ε hε ε' hε' e
    obtain ⟨m, rfl⟩ := Fspec ε hε
    obtain ⟨m', hb'⟩ := Fspec ε' hε'
    have t1 := (spec ε m).2.2.2.1
    have t2 := (spec ε' m').2.2.2.1
    rw [hb'] at t2
    rw [← e] at t2
    have := Combined.trace_word (wd ε) (wd ε') ((len ε).trans (len ε').symm) t1 t2
    exact List.ofFn_injective (List.append_cancel_left this)
  let X := F.image xf
  have cX : #X = #F := card_image_of_injOn inj
  have Xspec : ∀ x ∈ X, x.Coprime b ∧ (∃ tail : List Bool, trace b x (u ++ tail) x ∧
      (u ++ tail).length = t) ∧ (∀ k, L*b < runB b x k) ∧ ∀ k, runB b x k ∈ orbit b t x := by
    intro x hx
    obtain ⟨ε, hε, rfl⟩ := mem_image.1 hx
    obtain ⟨m, hbe⟩ := Fspec ε hε
    obtain ⟨_, _, c, tr, r, hi⟩ := spec ε m
    rw [hbe] at c tr r hi
    exact ⟨c, ⟨List.ofFn ε, tr, len ε⟩, hi, orbit_full tp r⟩
  have dpos : (0:ℚ) < #D.divisors := by exact_mod_cast card_pos.2 ne
  have c1 : (#(words u t a) : ℚ) ≤ #D.divisors * #X := by
    rw [cX]
    have := hF
    rw [div_le_iff₀ dpos] at this
    linarith
  have orb : #X ≤ t * #(X.image (orbit b t)) := by
    apply card_le_mul_card_image
    intro S hS
    calc #{x ∈ X | orbit b t x = S} ≤ #S := by
          apply card_le_card
          intro x hx
          obtain ⟨_, e⟩ := mem_filter.1 hx
          rw [← e]
          exact mem_image.2 ⟨0, mem_range.2 tp, rfl⟩
      _ ≤ t := by
          obtain ⟨x0, _, rfl⟩ := mem_image.1 hS
          exact card_image_le.trans (by simp)
  refine ⟨b, bD, ob, X, c1, ?_, Xspec⟩
  have : (#X : ℚ) ≤ t * #(X.image (orbit b t)) := by exact_mod_cast orb
  calc (#(words u t a) : ℚ) ≤ #D.divisors * #X := c1
    _ ≤ #D.divisors * (t * #(X.image (orbit b t))) := by gcongr
    _ = t * #D.divisors * #(X.image (orbit b t)) := by ring

end Collatz.SieveProof
