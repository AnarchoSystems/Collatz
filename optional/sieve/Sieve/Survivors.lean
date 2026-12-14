import Collatz.Fiber
import Collatz.Mirror

namespace Collatz.Survivors
open Family Progressions

variable {u v w : List Bool} {a p q : Nat}

/-- Strict growth of the nominal multiplier at every nonempty cut. -/
def Survives (w : List Bool) :=
  ∀ j, 0 < j → j ≤ w.length → 2^j < 3^count (w.take j)

private theorem charge_from (w : List Bool)
    (bound : ∀ j, j ≤ w.length → p*2^j ≤ q*3^count (w.take j)) :
    3*p*Family.correction w ≤ q*3^count w*count w := by
  induction w generalizing p q with
  | nil => simp [count,Family.correction]
  | cons b w ih =>
    have h : p ≤ q := by
      have := bound 0 (Nat.zero_le _)
      simp [count] at this
      simpa using this
    have r := ih (p:=p*2) (q:=q*3^b.toNat) (by
      intro j l
      have z := bound (j+1) (by simpa using l)
      rw [List.take_succ_cons,count,Nat.pow_add 3,Nat.pow_succ 2 j,Nat.mul_comm (2^j) 2,← Nat.mul_assoc,
        ← Nat.mul_assoc] at z
      exact z)
    rw [Family.correction,count,Nat.pow_add,Nat.mul_add (3*p),Nat.mul_add _ b.toNat]
    have f : 3*p*(b.toNat*3^count w) ≤ q*(3^b.toNat*3^count w)*b.toNat := by
      rcases Bool.eq_false_or_eq_true b with e | e
      · rw [e]
        simp
        exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 h))
          (Nat.le_of_eq (by ac_rfl))
      rw [e]
      simp
    rw [Nat.add_comm _ (3*p*_)]
    apply Nat.add_le_add f
    rw [Nat.mul_assoc q _ _] at r
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) r

theorem charge (h : Survives w) :
    3*Family.correction w ≤ 3^count w*count w := by
  have b := charge_from (p:=1) (q:=1) w (by
    intro j l
    rw [Nat.one_mul,Nat.one_mul]
    by_cases z : j = 0
    · rw [z]; simp [count]
    exact Nat.le_of_lt (h j (by omega) l))
  simpa using b

private theorem leading (h : Survives w) (l : 2 ≤ w.length) :
    ∃ r : List Bool, w = List.cons true (List.cons true r) := by
  rcases w with _ | ⟨b,w⟩
  · simp at l
  rcases w with _ | ⟨c,w⟩
  · simp at l
  have x := h 2 (by decide) l
  rcases Bool.eq_false_or_eq_true b with u | u
  · rcases Bool.eq_false_or_eq_true c with v | v
    · exact ⟨w,by rw [u,v]⟩
    rw [u,v] at x
    simp [count] at x
  rw [u] at x
  rcases Bool.eq_false_or_eq_true c with v | v
  · rw [v] at x; simp [count] at x
  rw [v] at x; simp [count] at x


/-- Corrections in a surviving ternary class agree modulo four too. -/
theorem spacing (hu : Survives u) (hv : Survives v)
    (len : u.length = v.length) (l : 2 ≤ u.length) (wt : count u = count v)
    (res : EqMod (3^count u) (Family.correction u) (Family.correction v)) :
    EqMod (4*3^count u) (Family.correction u) (Family.correction v) := by
  have four : EqMod 4 (Family.correction u) (Family.correction v) := by
    obtain ⟨x,g⟩ := leading hu l
    obtain ⟨y,h⟩ := leading hv (by omega)
    rw [g,h] at wt
    simp only [count] at wt
    have e : count x = count y := by omega
    rw [g,h]
    simp only [Family.correction,count,e]
    unfold EqMod
    omega
  have cop : Nat.Coprime 4 (3^count u) :=
    (show Nat.Coprime 4 3 by decide).pow_right _
  rcases Nat.le_total (Family.correction u) (Family.correction v) with a | a
  · exact ((EqMod.diff a).mpr (cop.mul_dvd_of_dvd_of_dvd
      ((EqMod.diff a).mp four.symm) ((EqMod.diff a).mp res.symm))).symm
  exact (EqMod.diff a).mpr (cop.mul_dvd_of_dvd_of_dvd
    ((EqMod.diff a).mp four) ((EqMod.diff a).mp res))

def code (w : List Bool) := Family.correction w / (4*3^count w)

theorem code_bound (h : Survives w) : code w ≤ count w / 12 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0 < 3) (n:=count w))
  have b := Nat.mul_le_mul_left 3 (Nat.mul_div_le (Family.correction w) (4*3^count w))
  apply Nat.le_trans _ (Nat.le_trans b (charge h))
  unfold code
  rw [show (12:Nat) = 3*4 by decide]
  exact Nat.le_of_eq (by ac_rfl)

theorem code_injective (hu : Survives u) (hv : Survives v)
    (len : u.length = v.length) (l : 2 ≤ u.length) (wt : count u = count v)
    (res : EqMod (3^count u) (Family.correction u) (Family.correction v))
    (eq : code u = code v) : u = v := by
  apply Fiber.correction_inj len wt
  have a := spacing hu hv len l wt res
  unfold EqMod at a
  unfold code at eq
  rw [← wt] at eq
  rw [← Nat.div_add_mod (Family.correction u) (4*3^count u),a,eq,Nat.div_add_mod]


private def verify (w : List Bool) :=
  (List.range w.length).all (fun i =>
    Nat.ble (2^(i+1)+1) (3^count (w.take (i+1))))

private theorem verified (h : verify w = true) : Survives w := by
  simp only [verify,List.all_eq_true,List.mem_range,Nat.ble_eq] at h
  intro j p l
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
  exact h i l

private def bits (b : Nat) := (List.range 34).map (fun i => b.testBit i)

def left := bits 11657730523
def right := bits 2444091135

theorem certificate :
    Survives left ∧ Survives right ∧
    left.length = 34 ∧ right.length = 34 ∧ count left = 22 ∧ count right = 22 ∧
    Family.correction left = 162145464701 ∧ Family.correction right = 36621226265 := by
  refine ⟨verified ?_,verified ?_,?_⟩
  · decide
  · decide
  decide

theorem merger (m : Nat) :
    run (15231450875+2^34*m) 34 = 27822043514+3^22*m ∧
    run (15231450879+2^34*m) 34 = 27822043514+3^22*m := by
  rw [affine,affine]
  rw [show run 15231450875 34 = 27822043514 by decide,
      show run 15231450879 34 = 27822043514 by decide,
      show odds 15231450875 34 = 22 by decide,
      show odds 15231450879 34 = 22 by decide]
  exact ⟨rfl,rfl⟩

theorem traces (m : Nat) :
    trace 1 (15231450875+2^34*m) left (27822043514+3^22*m) ∧
    trace 1 (15231450879+2^34*m) right (27822043514+3^22*m) := by
  obtain ⟨_,_,a,b,c,d,e,f⟩ := certificate
  refine ⟨realize rfl _ _ _ ?_,realize rfl _ _ _ ?_⟩
  · rw [a,c,e,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (2^34) (3^22)]
    omega
  rw [b,d,f,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (2^34) (3^22)]
  omega


private theorem solve (b : Nat) (pq : 0 < q) (unit : q.Coprime a) :
    ∃ m, q ∣ b+a*m := by
  obtain ⟨t,h,e⟩ := period q a pq unit
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h)
  rw [Nat.pow_succ'] at e
  refine ⟨a^i*((q-1)*b),?_⟩
  have g := (EqMod.refl b).add (e.mul (EqMod.refl ((q-1)*b)))
  have v : b+(q-1)*b = q*b := by
    rw [Nat.sub_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_left b pq
    omega
  rw [Nat.mul_assoc a,Nat.one_mul,v] at g
  exact Nat.dvd_of_mod_eq_zero (Eq.trans g (Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right q b)))

theorem suffix (w : List Bool) :
    ∃ m y, trace 1 (15231450875+2^34*m) (List.append left w) y ∧
      trace 1 (15231450879+2^34*m) (List.append right w) y := by
  have u : Nat.Coprime (2^w.length) (3^count w * 3^22) := by
    rw [← Nat.pow_add]
    exact (unit3 (pow_unit _)).pow_right _
  obtain ⟨m,y,e⟩ := solve (3^count w * 27822043514 + Family.correction w) (Nat.two_pow_pos _) u
  have s : trace 1 (27822043514+3^22*m) w y := by
    apply realize rfl
    rw [Nat.one_mul,Nat.mul_add,← Nat.mul_assoc,Nat.add_right_comm]
    exact e.symm
  have f := traces m
  exact ⟨m,y,(Pump.trace_append _ _).mpr ⟨_,f.1,s⟩,
    (Pump.trace_append _ _).mpr ⟨_,f.2,s⟩⟩

theorem append (hu : Survives u) (hv : Survives v) : Survives (List.append u v) := by
  intro j p l
  have size : (List.append u v).length = u.length + v.length := List.length_append
  rw [size] at l
  rcases Nat.le_total j u.length with a | a
  · have g : (List.append u v).take j = u.take j := List.take_append_of_le_length a
    rw [g]
    exact hu _ p a
  obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le a
  have g : (List.append u v).take j = List.append u (v.take r) := by
    rw [show (List.append u v).take j =
      List.append (u.take j) (v.take (j-u.length)) from List.take_append,
      List.take_of_length_le a,show j-u.length = r by omega]
  rw [g,h,show count (List.append u (v.take r)) =
    count u + count (v.take r) from Pump.count_append _ _,Nat.pow_add,Nat.pow_add]
  have z : 2^u.length ≤ 3^count u := by
    by_cases b : u.length = 0
    · rw [b,Nat.pow_zero]; exact Nat.pow_pos (by decide)
    have f := hu u.length (by omega) (Nat.le_refl _)
    rw [List.take_length] at f
    exact Nat.le_of_lt f
  by_cases b : r = 0
  · rw [b] at h
    have f := hu u.length (by omega) (Nat.le_refl _)
    simp [b,count]
    rw [List.take_length] at f
    exact f
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ z)
    (Nat.mul_lt_mul_of_pos_left (hv r (by omega) (by omega)) (Nat.pow_pos (by decide)))

theorem exclude (m : Nat) (least : ∀ z, 0 < z → z < 15231450879+2^34*m → ReachesOne z) :
    ReachesOne (15231450879+2^34*m) := by
  have h := forward _ 34 (least (15231450875+2^34*m) (by omega) (by omega))
  apply rewind _ 34
  rw [(merger m).2,← (merger m).1]
  exact h


theorem extensions (h : Survives w) :
    Survives (List.append left w) ∧ Survives (List.append right w) ∧
    Family.correction (List.append left w) =
      Family.correction (List.append right w) + 4*3^count (List.append right w) := by
  obtain ⟨hl,hr,a,b,c,d,e,f⟩ := certificate
  refine ⟨append hl h,append hr h,?_⟩
  have g (u : List Bool) : Family.correction (List.append u w) =
      3^count w * Family.correction u + 2^u.length * Family.correction w :=
    Pump.correction_append u w
  rw [g,g,show count (List.append right w) = count right + count w from
    Pump.count_append right w,a,b,d,e,f,Nat.pow_add]
  omega

theorem controls :
    Mirror.run 1948418309 34 = 3559016095 ∧ Mirror.run 1948418305 34 = 3559016095 ∧
    Mirror.odds 1948418309 34 = 22 ∧ Mirror.odds 1948418305 34 = 22 ∧
    runB 5 76157254375 34 = 139110217570 ∧ runB 5 76157254395 34 = 139110217570 := by
  decide

end Collatz.Survivors
