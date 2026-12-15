import Collatz.Imitate

/-!
# Depth-`k` residue certificates cannot exclude cycles

A certificate that reads the first `k` steps of an orbit modulo a power of two
— the parity word, the affine coefficients, the residues at each time — is the
cheapest kind of evidence in this tree. `Core.goodB`, `Maximal.necessary`, the
window tests and every "check the first `k` steps" criterion have this form.
This file records the uniform obstruction: for every horizon `k` and every
verified range `L` there is a translation `b ≡ 1 (mod 2^k)` whose map `T_b`
agrees with the ordinary map on all depth-`k` residue data at every start, and
which has a primitive cycle with all values above `L`.

The two ingredients are already in the tree:

* `Pump.two_insertions`: a `b ≡ 1 (mod M)`, coprime to 6, with a primitive
  cycle whose minimum exceeds any `L`;
* `Imitate.run_mod` and `Imitate.parity_mod`: translations agreeing modulo
  `2^k` give states agreeing modulo `2^(k-i)` through step `k`, with equal
  parities before step `k`.

`blind` combines them. The consequence for screening is stated as
`no_depth_certificate`: no predicate on depth-`k` residue data can hold for
the ordinary map and fail for every map with a nontrivial cycle above `L`,
whatever `k` and `L`. Formalizing "predicate on depth-`k` data" as an
arbitrary function of the truncated states makes this a theorem rather than a
slogan.

What the obstruction does not touch: the direction `3^a < 2^t` of
`Core.cycle_ratio`, the divisibility `D ∣ b·C(w)` and the primitivity of the
cycle at `b = 1`. Those are the inputs a cycle proof must use, and none of them
is a depth-`k` residue condition.
-/

namespace Collatz.DepthBlind

open Family Pump Imitate

/-- The translated map at `b = 1` is the ordinary shortcut map. -/
theorem runB_one (y i : Nat) : runB 1 y i = run y i := by
  induction i generalizing y with
  | zero => rfl
  | succ i ih => rw [runB, run, at_one, ih]

/-- **The blind spot.** For every horizon `k` and cutoff `L` there is an odd
`b ≡ 1 (mod 2^k)` with a primitive cycle above `L`, whose depth-`k` residue
data agrees with that of the ordinary map at every start. -/
theorem blind (k L : Nat) :
    ∃ b x T, L < x ∧ b % 2^k = 1 % 2^k ∧ b % 2 = 1 ∧ 0 < T ∧
      runB b x T = x ∧ (∀ j, x ≤ runB b x j) ∧ x.Coprime b ∧
      (∀ y i, i ≤ k → runB b y i % 2^(k-i) = run y i % 2^(k-i)) ∧
      (∀ y i, i < k → runB b y i % 2 = run y i % 2) := by
  obtain ⟨b, x, T, hL, -, hmod, hodd, -, hcop, hT, hcyc, hmin, -⟩ :=
    two_insertions (2^k) L (Nat.two_pow_pos k)
  refine ⟨b, x, T, hL, hmod, hodd, hT, hcyc, hmin, hcop, ?_, ?_⟩
  · intro y i hi
    have hb : b % (2^((k-i)+i)*1) = 1 % (2^((k-i)+i)*1) := by
      rw [show (k-i)+i = k by omega, Nat.mul_one]
      exact hmod
    have h := run_mod 1 i (k-i) y y hb rfl
    rw [Nat.mul_one] at h
    rw [h, runB_one]
  · intro y i hi
    have hb : b % (2^k*1) = 1 % (2^k*1) := by rw [Nat.mul_one]; exact hmod
    have h := parity_mod (b := b) (b' := 1) (x := y) (x' := y) 1 k hb rfl i hi
    rw [h, runB_one]

/-- **No depth-`k` certificate.** Let `P` be any predicate of the truncated
states of the first `k` steps — any property of the function
`i ↦ (orbit at time min i k) mod 2^(k - min i k)`, read at every start. If `P`
holds for the ordinary map then it holds for a map with a primitive cycle all
of whose values exceed `L`. -/
theorem no_depth_certificate (k L : Nat)
    (P : (Nat → Nat → Nat) → Prop)
    (hP : P (fun y i => run y (min i k) % 2^(k - min i k))) :
    ∃ b x T, L < x ∧ 0 < T ∧ runB b x T = x ∧ (∀ j, x ≤ runB b x j) ∧
      x.Coprime b ∧ P (fun y i => runB b y (min i k) % 2^(k - min i k)) := by
  obtain ⟨b, x, T, hL, -, -, hT, hcyc, hmin, hcop, hres, -⟩ := blind k L
  refine ⟨b, x, T, hL, hT, hcyc, hmin, hcop, ?_⟩
  have e : (fun y i => runB b y (min i k) % 2^(k - min i k))
      = (fun y i => run y (min i k) % 2^(k - min i k)) := by
    funext y i
    exact hres y (min i k) (Nat.min_le_right i k)
  rw [e]
  exact hP

end Collatz.DepthBlind
