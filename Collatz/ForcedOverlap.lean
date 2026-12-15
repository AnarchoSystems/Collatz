import Collatz.SharpCylinder
import Collatz.Factors

/-! Exact residue spacing at the boundaries of repeated affine segments. -/
namespace Collatz.ForcedOverlap
open Progressions

def geom (a b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => a * geom a b n + b^n

theorem telescope (a b n : Nat) :
    a * geom a b n + b^n = b * geom a b n + a^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, Nat.pow_succ, Nat.pow_succ]
    grind

theorem symmetric (a b n : Nat) : geom a b n = geom b a n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [geom, geom, telescope, ih]

theorem compose (a b d n : Nat) :
    geom a b (d*n) = geom a b d * geom (a^d) (b^d) n := by
  have add (i j : Nat) : geom a b (i+j) = a^j * geom a b i + b^i * geom a b j := by
    induction j with
    | zero => simp [geom]
    | succ j ih =>
      rw [← Nat.add_assoc, geom, ih, geom, Nat.pow_add, Nat.pow_succ]
      grind
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [Nat.mul_succ, add, ih, geom, Nat.pow_mul]
    grind

private theorem expansion (b d c n : Nat) :
    ∃ r, 2*b^2*geom (b+d*c) b n + n*b^n*d*c =
      2*n*b^(n+1) + n*n*b^n*d*c + d*d*r := by
  induction n with
  | zero => exact ⟨0, by simp [geom]⟩
  | succ n ih =>
    obtain ⟨r,h⟩ := ih
    obtain ⟨w,hw⟩ : ∃ w, n*n = n+w := Nat.exists_eq_add_of_le (by
      by_cases hn : n=0
      · simp [hn]
      exact Nat.le_mul_of_pos_right _ (by omega))
    refine ⟨(b+d*c)*r + w*b^n*c*c, ?_⟩
    rw [hw, Nat.pow_succ] at h
    rw [geom, Nat.pow_succ b (n+1), Nat.pow_succ b n]
    have u := congrArg (fun x => (b+d*c)*x) h
    have v := congrArg (fun x => x*b^n*b*d*c) hw
    grind

private theorem first {b d : Nat} (odd : Nat.Coprime d 2) (unit : Nat.Coprime d b)
    (c n : Nat) : d ∣ geom (b+d*c) b n ↔ d ∣ n := by
  obtain ⟨r,h⟩ := expansion b d c n
  have t (z : Nat) : d ∣ z*d*c := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left ..) _
  have s := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right d d) r
  have e : d ∣ 2*b^2*geom (b+d*c) b n ↔ d ∣ 2*n*b^(n+1) := by
    rw [← Nat.dvd_add_left (t (n*b^n)), h, Nat.dvd_add_left s, Nat.dvd_add_left (t _)]
  exact ⟨fun u => odd.dvd_of_dvd_mul_left ((unit.pow_right _).dvd_of_dvd_mul_right
      (e.mp (Nat.dvd_mul_left_of_dvd u _))),
    fun u => (odd.mul_right (unit.pow_right 2)).dvd_of_dvd_mul_left
      (e.mpr (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left_of_dvd u _) _))⟩

private theorem lift {b d : Nat} (pd : 0 < d) (odd : Nat.Coprime d 2)
    (unit : Nat.Coprime d b) (c : Nat) :
    ∃ s, geom (b+d*c) b d = d*s ∧ Nat.Coprime d s := by
  obtain ⟨s,hs⟩ := (first odd unit c d).mpr (Nat.dvd_refl _)
  refine ⟨s,hs,?_⟩
  obtain ⟨r,h⟩ := expansion b d c d
  rw [hs] at h
  have eq : 2*b^2*s + d*(b^d*c) = 2*b^(d+1) + d*(d*b^d*c+r) := by
    apply Nat.eq_of_mul_eq_mul_left pd
    grind
  have g : Nat.gcd d s ∣ d := Nat.gcd_dvd_left ..
  have u := Nat.dvd_add (Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right d s) (2*b^2))
    (Nat.dvd_mul_right_of_dvd g (b^d*c))
  rw [eq, Nat.dvd_add_left (Nat.dvd_mul_right_of_dvd g _)] at u
  exact (Nat.Coprime.coprime_dvd_left g (odd.mul_right (unit.pow_right (d+1)))).eq_one_of_dvd u

private theorem ordered {a b d : Nat} (pd : 0 < d) (odd : Nat.Coprime d 2)
    (unit : Nat.Coprime d b) (le : b ≤ a) (eq : EqMod d a b) (e n : Nat) :
    d^e ∣ geom a b n ↔ d^e ∣ n := by
  induction e generalizing a b n with
  | zero => simp
  | succ e ih =>
    obtain ⟨c,hc⟩ := (EqMod.diff le).mp eq
    have ha : a = b+d*c := by omega
    by_cases hn : d ∣ n
    · obtain ⟨m,rfl⟩ := hn
      obtain ⟨s,hs,us⟩ := lift pd odd unit c
      rw [← ha] at hs
      have ep : EqMod d (a^d) (b^d) := by
        suffices ∀ i, EqMod d (a^i) (b^i) from this d
        intro i
        induction i with
        | zero => exact EqMod.refl _
        | succ i hyp => rw [Nat.pow_succ, Nat.pow_succ]; exact hyp.mul eq
      rw [compose, hs, Nat.pow_succ', Nat.mul_assoc, Nat.mul_dvd_mul_iff_left pd,
        Nat.mul_dvd_mul_iff_left pd, ← ih (unit.pow_right d) (Nat.pow_le_pow_left le d) ep m]
      exact ⟨(us.pow_left e).dvd_of_dvd_mul_left, fun h => Nat.dvd_mul_left_of_dvd h _⟩
    · have h : d ∣ d^(e+1) := by rw [Nat.pow_succ']; exact Nat.dvd_mul_right ..
      rw [ha]
      exact iff_of_false (fun u => hn ((first odd unit c n).mp (Nat.dvd_trans h u)))
        (fun u => hn (Nat.dvd_trans h u))

theorem spacing {a b d : Nat} (pd : 0 < d) (odd : Nat.Coprime d 2)
    (unit : Nat.Coprime d b) (eq : EqMod d a b) (e n : Nat) :
    d^e ∣ geom a b n ↔ d^e ∣ n := by
  rcases Nat.le_total b a with le|le
  · exact ordered pd odd unit le eq e n
  have ua : Nat.Coprime d a := by
    unfold EqMod at eq
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, eq, ← Nat.gcd_rec]
    exact unit
  rw [symmetric]
  exact ordered pd odd ua le eq.symm e n

private theorem cancel {d a b u : Nat} (unit : Nat.Coprime d u) :
    EqMod d (u*a) (u*b) ↔ EqMod d a b :=
  ⟨fun h => h.cancelMul unit, fun h => (EqMod.refl u).mul h⟩

private theorem scale {d a b : Nat} (unit : Nat.Coprime d (SharpCylinder.delta a b))
    (e n : Nat) : EqMod (d^e) (n*a) (n*b) ↔ d^e ∣ n := by
  have aux {x y : Nat} (le : y ≤ x) (h : Nat.Coprime d (x-y)) :
      EqMod (d^e) (n*x) (n*y) ↔ d^e ∣ n := by
    rw [EqMod.diff (Nat.mul_le_mul_left n le), ← Nat.mul_sub]
    exact ⟨(h.pow_left e).dvd_of_dvd_mul_right, fun u => Nat.dvd_mul_right_of_dvd u _⟩
  unfold SharpCylinder.delta at unit
  rcases Nat.le_total b a with le|le
  · rw [Nat.sub_eq_zero_of_le le, Nat.add_zero] at unit
    exact aux le unit
  rw [Nat.sub_eq_zero_of_le le, Nat.zero_add] at unit
  exact ⟨fun h => (aux le unit).mp h.symm, fun h => ((aux le unit).mpr h).symm⟩

theorem affine_spacing {a b c d N : Nat} {X : Nat → Nat}
    (pd : 0 < d) (odd : Nat.Coprime d 2) (unit : Nat.Coprime d b)
    (eq : EqMod d a b) (kick : Nat.Coprime d c)
    (step : ∀ i < N, b*X (i+1) = a*X i+c) (e : Nat) :
    EqMod (d^e) (X N) (X 0) ↔ d^e ∣ N := by
  have h : b^N*X N = a^N*X 0 + geom a b N*c := by
    induction N with
    | zero => simp [geom]
    | succ n ih =>
      have u := ih (fun i hi => step i (by omega))
      have v := step n (by omega)
      rw [geom, Nat.pow_succ, Nat.pow_succ]
      grind
  have t := telescope a b N
  have ident : b^N*X N + geom a b N*(b*X 0) =
      geom a b N*(a*X 0+c) + b^N*X 0 := by
    have := congrArg (fun z => z*X 0) t
    grind
  let g := Nat.gcd d (SharpCylinder.delta (a*X 0+c) (b*X 0))
  have gd : g ∣ d := Nat.gcd_dvd_left ..
  have gu : Nat.Coprime d (SharpCylinder.delta (a*X 0+c) (b*X 0)) := by
    have v : EqMod g (a*X 0+c) (b*X 0) := by
      have l : g ∣ (a*X 0+c-b*X 0)+(b*X 0-(a*X 0+c)) := Nat.gcd_dvd_right ..
      rcases Nat.le_total (b*X 0) (a*X 0+c) with le|le
      · rw [Nat.sub_eq_zero_of_le le, Nat.add_zero] at l
        exact (EqMod.diff le).mpr l
      rw [Nat.sub_eq_zero_of_le le, Nat.zero_add] at l
      exact ((EqMod.diff le).mpr l).symm
    have w := v.trans ((eq.weaken gd).mul (EqMod.refl (X 0))).symm
    rw [Nat.add_comm] at w
    have z : EqMod g c 0 := EqMod.cancelAdd (u := a*X 0) (by rw [Nat.zero_add]; exact w)
    exact (Nat.Coprime.coprime_dvd_left gd kick).eq_one_of_dvd
      (Nat.dvd_of_mod_eq_zero (by simpa [EqMod] using z))
  rw [← spacing pd odd unit eq e N, ← scale gu, ← cancel (unit.pow e N)]
  constructor
  · intro l
    apply EqMod.cancelAdd (u := b^N*X 0)
    rw [← ident, Nat.add_comm _ (b^N*X 0)]
    exact l.add (EqMod.refl _)
  · intro l
    apply EqMod.cancelAdd (u := geom a b N*(b*X 0))
    rw [ident, Nat.add_comm (b^N*X 0)]
    exact l.add (EqMod.refl _)

private theorem transfer {x y k : Nat} (h : Factors.block x k = Factors.block y k) :
    2^k * run y k = Moving.slope x k * y + Moving.offset 0 x k := by
  have v : 2^k * run x k = Moving.slope x k * x + Moving.offset 0 x k := by
    simpa [Moving.value, run] using Moving.affine 0 x k
  have go {u w : Nat} (l : u ≤ w) (b : Factors.block u k = Factors.block w k)
      (bx : Factors.block u k = Factors.block x k) :
      2^k * run w k + Moving.slope x k * u = 2^k * run u k + Moving.slope x k * w := by
    have same {r s t : Nat} (eq : Factors.block r t = Factors.block s t) :
        odds r t = odds s t := by
      induction t generalizing r s with
      | zero => rfl
      | succ t ih =>
        simp only [Factors.block, List.cons.injEq] at eq
        rw [odds, odds, eq.1, ih eq.2]
    -- Express the slope using the first copy of the word.
    obtain ⟨j,hj⟩ := Factors.divides l b
    have hw : w = u+2^k*j := by omega
    rw [hw, affine, Moving.slope]
    have eq : odds u k = odds x k := same bx
    rw [eq]
    grind
  rcases Nat.le_total x y with l|l
  · have := go l h rfl
    omega
  have := go l h.symm h.symm
  omega

def Repeats (x k N : Nat) : Prop :=
  ∀ i < N, Factors.block x k = Factors.block (run x (k*i)) k

theorem boundaries {x k N d : Nat} (rep : Repeats x k N)
    (pd : 0 < d) (odd : Nat.Coprime d 2) (eq : EqMod d (Moving.slope x k) (2^k))
    (kick : Nat.Coprime d (Moving.offset 0 x k)) (e : Nat) {i j : Nat}
    (l : i ≤ j) (u : j ≤ N) :
    EqMod (d^e) (run x (k*j)) (run x (k*i)) ↔ d^e ∣ j-i := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_sub_cancel_left]
  apply affine_spacing (X := fun t => run x (k*(i+t))) pd odd (odd.pow_right k) eq kick
  intro t ht
  rw [← Nat.add_assoc, Nat.mul_succ, run_add]
  exact transfer (rep _ (by omega))

private theorem onto {m : Nat} (hm : 0 < m) (f : Nat → Nat)
    (inj : ∀ i j, i < j → j < m → ¬ EqMod m (f j) (f i)) (y : Nat) :
    ∃ i < m, EqMod m (f i) y := by
  cases m with
  | zero => omega
  | succ b =>
    let g := fun i => (if i < b+1 then f i else y) % (b+1)
    obtain ⟨i,j,l,u,h⟩ := pigeon b g (fun i _ => Nat.le_of_lt_succ (Nat.mod_lt _ hm))
    unfold g at h
    rw [ite_eq_left (by omega : i < b+1)] at h
    split at h
    · exact False.elim (inj i j (by omega) (by omega) (Eq.symm h))
    exact ⟨i,by omega,h⟩

/-- Each complete window of boundaries visits every residue. -/
theorem visit {x k N d : Nat} (rep : Repeats x k N)
    (pd : 0 < d) (odd : Nat.Coprime d 2) (eq : EqMod d (Moving.slope x k) (2^k))
    (kick : Nat.Coprime d (Moving.offset 0 x k)) (e s y : Nat) (len : s+d^e ≤ N+1) :
    ∃ i < d^e, EqMod (d^e) (run x (k*(s+i))) y := by
  apply onto (Nat.pow_pos pd) (fun i => run x (k*(s+i))) _ y
  intro i j l u h
  have v := (boundaries rep pd odd eq kick e (i := s+i) (j := s+j)
    (by omega) (by omega)).mp h
  have := Nat.le_of_dvd (by omega : 0 < s+j-(s+i)) v
  omega

def samples (x k s n : Nat) :=
  DiagonalProduct.block (fun i => run x (k*(s+i))) n

theorem forced {x k N d : Nat} (rep : Repeats x k N)
    (pd : 0 < d) (odd : Nat.Coprime d 2) (eq : EqMod d (Moving.slope x k) (2^k))
    (kick : Nat.Coprime d (Moving.offset 0 x k)) (e s t : Nat)
    (hs : s+d^e ≤ N+1) (ht : t+d^e ≤ N+1) :
    d^e ∣ Nat.gcd (samples x k s (d^e)) (samples x k t (d^e)) := by
  suffices ∀ b, b+d^e ≤ N+1 → d^e ∣ samples x k b (d^e) from
    Nat.dvd_gcd (this s hs) (this t ht)
  intro b hb
  obtain ⟨i,hi,h⟩ := visit rep pd odd eq kick e b 0 hb
  have u : d^e ∣ run x (k*(b+i)) := Nat.dvd_of_mod_eq_zero (by simpa [EqMod] using h)
  suffices ∀ n, i < n → d^e ∣ samples x k b n from this _ hi
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn
    unfold samples
    rw [DiagonalProduct.block]
    by_cases v : i = n
    · subst n; exact Nat.dvd_mul_left_of_dvd u _
    exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _

end Collatz.ForcedOverlap
