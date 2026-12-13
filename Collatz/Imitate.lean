import Collatz.Pump

/-! A4: translations that agree modulo 2^k m and starts that agree modulo
2^k m give states agreeing modulo 2^(k-i) m through step k, with equal
parities before step k. With A1 this lets a pumped cycle copy the residue
data of any given cycle through k steps, from the same start. -/
namespace Collatz.Imitate
open Family Pump

theorem half_mod {a a' N : Nat} (h : a%(2*N) = a'%(2*N)) : (a/2)%N = (a'/2)%N := by
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, h]

theorem weaken {a a' N d : Nat} (dv : d ∣ N) (h : a%N = a'%N) : a%d = a'%d := by
  rw [← Nat.mod_mod_of_dvd a dv, h, Nat.mod_mod_of_dvd a' dv]

/-- One step loses one factor of two of the modulus. -/
theorem step_mod {b b' x x' j m : Nat} (hb : b%(2^(j+1)*m) = b'%(2^(j+1)*m))
    (hx : x%(2^(j+1)*m) = x'%(2^(j+1)*m)) :
    x%2 = x'%2 ∧ stepB b x%(2^j*m) = stepB b' x'%(2^j*m) := by
  have e : 2^(j+1)*m = 2*(2^j*m) := by rw [Nat.pow_succ]; ac_rfl
  rw [e] at hb hx
  have p : x%2 = x'%2 := weaken (Nat.dvd_mul_right 2 _) hx
  refine ⟨p, ?_⟩
  unfold stepB
  by_cases ev : x%2 = 0
  · rw [if_pos ev, if_pos (p ▸ ev)]
    exact half_mod hx
  · rw [if_neg ev, if_neg (p ▸ ev)]
    apply half_mod
    rw [Nat.add_mod, Nat.mul_mod, hx, ← Nat.mul_mod, hb, ← Nat.add_mod]

/-- **A4.** After i steps the states agree modulo 2^j m when translations
and starts agree modulo 2^(j+i) m. -/
theorem run_mod (m : Nat) {b b' : Nat} (i : Nat) :
    ∀ j x x', b%(2^(j+i)*m) = b'%(2^(j+i)*m) → x%(2^(j+i)*m) = x'%(2^(j+i)*m) →
      runB b x i%(2^j*m) = runB b' x' i%(2^j*m) := by
  induction i with
  | zero => intro j x x' _ hx; simpa [runB] using hx
  | succ i ih =>
    intro j x x' hb hx
    rw [show j+(i+1) = (j+i)+1 by omega] at hb hx
    have s := (step_mod hb hx).2
    have hb' : b%(2^(j+i)*m) = b'%(2^(j+i)*m) :=
      weaken (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) m) hb
    exact ih j _ _ hb' s

/-- The parities agree before step k. -/
theorem parity_mod (m k : Nat) {b b' x x' : Nat} (hb : b%(2^k*m) = b'%(2^k*m))
    (hx : x%(2^k*m) = x'%(2^k*m)) (i : Nat) (lt : i < k) :
    runB b x i%2 = runB b' x' i%2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = (j+1)+i := ⟨k-i-1, by omega⟩
  have := run_mod m i (j+1) x x' hb hx
  have hb' : b%(2^(j+1)*m) = b'%(2^(j+1)*m) :=
    weaken (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) m) hb
  exact (step_mod hb' this).1

def rep (r : Nat) (u : List Bool) : List Bool := (List.replicate r u).flatten

theorem rep_trace {b x : Nat} {u : List Bool} (h : trace b x u x) (r : Nat) :
    trace b x (rep r u) x := by
  induction r with
  | zero => simp [rep, trace]
  | succ r ih =>
    rw [rep, List.replicate_succ, List.flatten_cons]
    exact (trace_append _ _).mpr ⟨x, h, ih⟩

theorem rep_length (r : Nat) (u : List Bool) : (rep r u).length = r*u.length := by
  induction r with
  | zero => simp [rep]
  | succ r ih =>
    simp only [rep, List.replicate_succ, List.flatten_cons, List.length_append] at ih ⊢
    rw [ih, Nat.succ_mul, Nat.add_comm]

/-- **A4, pumped.** Any T_b cycle through x has, for every k, m > 0 and N,
a T_b' cycle through the same x with b' ≡ b mod 2^k m and b' > N. Its
word begins with the old cycle repeated, and its states agree with the
old orbit modulo 2^(k-i) m for every i ≤ k. -/
theorem imitate {b x : Nat} (o : b%2=1) (v : List Bool) (r : trace b x (true::v) x)
    (m k N : Nat) (pm : 0<m) :
    ∃ b' : Nat, ∃ w : List Bool, N<b' ∧ b'%(2^k*m) = b%(2^k*m) ∧ b'%2=1 ∧
      trace b' x (rep (2^k*m) (true::v) ++ w) x ∧
      ∀ i ≤ k, runB b' x i%(2^(k-i)*m) = runB b x i%(2^(k-i)*m) := by
  have Mp : 0 < 2^k*m := Nat.mul_pos (Nat.two_pow_pos k) pm
  obtain ⟨R, eR⟩ : ∃ R, 2^k*m = R+1 := ⟨2^k*m-1, by omega⟩
  let v' := v ++ rep R (true::v)
  have ev : rep (2^k*m) (true::v) = true::v' := by
    simp [eR, rep, List.replicate_succ, v']
  have tr : trace b x (true::v') x := ev ▸ rep_trace r _
  have le : 2^k*m ≤ 2^(true::v').length := by
    rw [← ev, rep_length]
    calc 2^k*m ≤ 2^(2^k*m) := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by simp))
  obtain ⟨j, h, _, Nh, e⟩ := increment _ (2^k*m) _ N (odd_correction v') Mp le
  obtain ⟨o', t'⟩ := pump o v' tr e
  have ox : x%2 = 1 := by simpa using r.1
  refine ⟨b+x*(2^k*m)*h, List.replicate j false, ?_, pump_mod, o', ev ▸ t', ?_⟩
  · have : h ≤ x*(2^k*m)*h :=
      Nat.le_mul_of_pos_left h (Nat.mul_pos (by omega) Mp)
    omega
  · intro i le
    have := run_mod m i (k-i) x x (b := b+x*(2^k*m)*h) (b' := b)
    rw [show k-i+i = k by omega] at this
    exact this pump_mod rfl

end Collatz.Imitate
