import obstructions.ancestors.Windows

namespace Collatz.Routes

open Progressions

/- R is the numerator for the formal image of r along a given word.
   If 2^t m = R + 3^j l, that word is realized starting at r+l. -/
inductive Route (r : Nat) : Nat → Nat → Nat → Prop
  | start : Route r 0 0 r
  | even {t j R} : Route r t j R → Route r (t+1) j R
  | odd {t j R} : Route r t j R → Route r (t+1) (j+1) (3*R+2^t)

variable {r t j R s k B q x y : Nat}

theorem Route.pad (a : Route r t j R) (n : Nat) : Route r (t+n) j R := by
  induction n with
  | zero => exact a
  | succ n ih => exact ih.even

theorem Route.join (a : Route r t j R) (b : Route 0 s k B) :
    Route r (t+s) (j+k) (3^k*R + 2^t*B) := by
  induction b with
  | start => simpa
  | even _ ih => exact ih.even
  | @odd s k B _ ih =>
    rw [show 3^(k+1)*R+2^t*(3*B+2^s) = 3*(3^k*R+2^t*B)+2^(t+s) by
      rw [Nat.pow_succ,Nat.pow_add]; grind]
    exact ih.odd

theorem Route.lower (a : Route r t j R) : 3^j*r ≤ R := by
  induction a with
  | start => simp
  | even _ ih => exact ih
  | @odd t j R _ ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm]
    have := Nat.mul_le_mul_right 3 ih
    have := Nat.pow_pos (by decide : 0 < 2) (n:=t)
    omega

theorem Route.upper (a : Route r t j R) : R ≤ 2^t * (3^j*(r+1)) := by
  induction a with
  | start => simp
  | even _ ih =>
    rw [Nat.pow_succ,Nat.mul_right_comm]
    omega
  | @odd t j R a ih =>
    have p : 0 < 3^j*(r+1) := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
    have l := Nat.le_mul_of_pos_right (2^t) p
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm (3^j),
      Nat.mul_assoc (2^t),Nat.mul_left_comm 2,Nat.mul_comm 2 3,← Nat.mul_assoc (2^t)]
    omega

theorem Route.solve (a : Route r t j R) (l m : Nat) (e : 2^t*m = R+3^j*l) :
    run (r+l) t = m ∧ odds (r+l) t = j := by
  induction a generalizing m with
  | start => simp [run,odds] at *; omega
  | @even t j R _ ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at e
    obtain ⟨f,g⟩ := ih _ e
    rw [run_add,odds_add,f,g]
    simp [run,odds,step]
  | @odd t j R _ ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc,Nat.mul_right_comm (3^j)] at e
    have l' : 0 < 2^t := Nat.pow_pos (by decide)
    have hm : 1 ≤ 2*m := by
      by_cases z : m = 0
      · simp [z] at e; omega
      omega
    have f : 2^t*(2*m-1) = 3*(R+3^j*l) := by rw [Nat.mul_sub,Nat.mul_one]; omega
    have d := (unit3 (pow_unit t)).symm.dvd_of_dvd_mul_left
      (show 3 ∣ 2^t*(2*m-1) from ⟨_,f⟩)
    obtain ⟨n,h⟩ := d
    rw [h,Nat.mul_left_comm] at f
    obtain ⟨p,w⟩ := ih _ (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) f)
    rw [run_add,odds_add,p,w]
    have v : step n = m := by unfold step; split <;> omega
    simp [run,odds,v,show n%2 = 1 by omega]

theorem ones (n : Nat) : ∃ c, Route 0 n n c := by
  induction n with
  | zero => exact ⟨0,.start⟩
  | succ n ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,h.odd⟩

-- The two words finish with OE and EO followed by padding. Their
-- offsets differ by 1 modulo q. Both multipliers act as identities.
theorem tiles (o : q%2 = 1) (u : q%3 ≠ 0) :
    ∃ t j a b, Route 0 t j a ∧ Route 0 t j b ∧ EqMod q b (a+1) ∧
      EqMod q (2^t) 1 ∧ EqMod q (3^j) 1 := by
  obtain ⟨d,l,f⟩ := period q 2 (by omega) (unit2 o)
  obtain ⟨j,p,g⟩ := period q 3 (by omega) (unit3 u)
  have aux (i : Nat) : EqMod q (2^(d*i)) 1 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Nat.mul_succ,Nat.pow_add]; exact ih.mul f
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨c,h⟩ := ones j
    obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left j l)
    have w := h.pad i
    rw [← e] at w
    have b := w.odd.even.pad (2*d-2)
    have a := w.even.odd.pad (2*d-2)
    refine ⟨_,_,_,_,b,a,?_,?_,g⟩
    · rw [Nat.pow_succ, Nat.mul_two,← Nat.add_assoc]
      exact (EqMod.refl _).add (aux j)
    · rw [show d*j+1+1+(2*d-2) = d*(j+2) by rw [Nat.mul_add,Nat.mul_two]; omega]
      exact aux _

theorem cover (r : Nat) (o : q%2 = 1) (u : q%3 ≠ 0) :
    ∃ t j, ∀ x, ∃ R, Route r t j R ∧ EqMod q R x := by
  obtain ⟨t,j,a,b,p,v,d,h,g⟩ := tiles o u
  have aux (n : Nat) : EqMod q (2^(t*n)) 1 ∧
      ∀ i ≤ n, ∃ R, Route r (t*n) (j*n) R ∧ EqMod q R (r+n*a+i) := by
    induction n with
    | zero =>
      refine ⟨.refl _,fun i l => ?_⟩
      have : i = 0 := by omega
      subst i
      exact ⟨r,.start,by simp [EqMod]⟩
    | succ n ih =>
      rw [Nat.mul_succ,Nat.mul_succ]
      refine ⟨by rw [Nat.pow_add]; exact ih.1.mul h,fun i l => ?_⟩
      cases i with
      | zero =>
        obtain ⟨R,w,e⟩ := ih.2 0 (Nat.zero_le _)
        refine ⟨_,w.join p,?_⟩
        have z := (g.mul e).add (ih.1.mul (EqMod.refl a))
        rw [Nat.one_mul,Nat.one_mul] at z
        rw [Nat.succ_mul,← Nat.add_assoc]
        exact z
      | succ i =>
        obtain ⟨R,w,e⟩ := ih.2 i (by omega)
        refine ⟨_,w.join v,?_⟩
        have z := (g.mul e).add (ih.1.mul d)
        rw [Nat.one_mul,Nat.one_mul] at z
        rw [Nat.succ_mul,show r+(n*a+a)+(i+1) = r+n*a+i+(a+1) by omega]
        exact z
  refine ⟨t*q,j*q,fun x => ?_⟩
  let y := r+q*a
  let z := x+q*y-y
  have hq : 0 < q := by omega
  obtain ⟨R,w,e⟩ := (aux q).2 (z%q) (Nat.le_of_lt (Nat.mod_lt _ hq))
  refine ⟨_,w,e.trans ?_⟩
  change (y+z%q)%q = x%q
  have l := Nat.le_mul_of_pos_left y hq
  rw [Nat.add_mod_mod,show y+z = x+q*y by unfold z; omega,Nat.add_mul_mod_self_left]

theorem remainder (x y d : Nat) (hd : 0 < d) :
    ∃ z, EqMod d (x+z) y := by
  have l := Nat.le_mul_of_pos_left x hd
  refine ⟨y+d*x-x,?_⟩
  rw [Nat.add_sub_of_le (by omega)]
  exact Nat.add_mul_mod_self_left ..

theorem affine_cover {m w : Nat} (o : q%2 = 1) (hw : 0 < w)
    (jump : Jump (q*3^w)) (hm : m%3 ≠ 0) (B t k : Nat) (hb : B%3 = 0)
    (h : ∀ x, ∃ R, Route r t j R ∧ EqMod q R x) (A : Nat) :
    ∃ R i, Route r t j R ∧ EqMod (q*3^w*3^k) (3^w*R+B+2^(A+i)) m := by
  have hq : 0 < q := by omega
  have hp : 0 < 3^w := Nat.pow_pos (by decide)
  have hd : 3 ∣ 3^w := Nat.pow_dvd_pow _ hw
  obtain ⟨z,f⟩ := remainder B m (3^w) hp
  have uz : z%3 ≠ 0 := by
    have e := f.weaken hd
    unfold EqMod at e
    rw [Nat.add_mod,hb] at e
    omega
  obtain ⟨i,p⟩ := power_to_unit w (2^A) z (pow_unit A) uz
  rw [← Nat.pow_add,Nat.add_comm] at p
  have low := ((EqMod.refl B).add p).trans f
  obtain ⟨y,g⟩ := remainder (B+2^(A+i)) m (q*3^w) (Nat.mul_pos hq hp)
  have v := g.weaken (Nat.dvd_mul_left (3^w) q)
  have dz : 3^w ∣ y := by
    have a := v.trans low.symm
    rw [Nat.add_comm] at a
    have b : EqMod (3^w) y 0 := EqMod.cancelAdd (u:=B+2^(A+i)) (by rw [Nat.zero_add]; exact a)
    exact Nat.dvd_of_mod_eq_zero (Eq.trans b (Nat.zero_mod _))
  obtain ⟨u,rfl⟩ := dz
  obtain ⟨R,a,e⟩ := h u
  have mult : EqMod (q*3^w) (3^w*R) (3^w*u) := by
    obtain ⟨b,c,f⟩ := Nat.mod_eq_mod_iff.mp e
    refine Nat.mod_eq_mod_iff.mpr ⟨b,c,?_⟩
    rw [Nat.mul_comm q, Nat.mul_left_comm b (3^w),Nat.mul_left_comm c (3^w),
      ← Nat.left_distrib,← Nat.left_distrib,f]
  have base := (mult.add (EqMod.refl (B+2^(A+i)))).trans (by rw [Nat.add_comm]; exact g)
  let D := q*3^w
  obtain ⟨z',l⟩ := remainder (3^w*R+B) m (D*3^k)
    (Nat.mul_pos (Nat.mul_pos hq hp) (Nat.pow_pos (by decide)))
  have l' := l.weaken (Nat.dvd_mul_right D (3^k))
  rw [← Nat.add_assoc] at base
  have d := base.trans l'.symm
  rw [Nat.add_comm _ (2^(A+i)),Nat.add_comm _ z'] at d
  obtain ⟨b,r⟩ := lift_digits k (Nat.dvd_trans hd (Nat.dvd_mul_left _ q)) jump
    (pow_unit _) d.cancelAdd
  rw [← Nat.pow_add,Nat.add_comm b, Nat.add_assoc] at r
  exact ⟨_,i+b,a,((EqMod.refl _).add r).trans l⟩

-- A fixed number of odd steps suffices, even if the total length
-- is prescribed, provided it is sufficiently large.
theorem control (r k : Nat) (o : q%2 = 1) (u : q%3 ≠ 0) :
    ∃ J L, ∀ T ≥ L, ∀ m : Nat, m%3 ≠ 0 →
      ∃ R, Route r T J R ∧ EqMod (3^J*(q*3^k)) R (2^T*m) := by
  obtain ⟨t,j,h⟩ := cover r o u
  obtain ⟨w,hw,g⟩ := find_jump q o
  cases w with
  | zero => omega
  | succ w =>
    obtain ⟨B,b⟩ := ones w
    let J := j+w+1
    let D := 3^J*(q*3^k)
    have od : D%2 = 1 := by
      unfold D
      rw [Nat.mul_mod,odd_pow,Nat.mul_mod q,o,odd_pow]
    obtain ⟨P,hP,p⟩ := period D 2 (by omega) (unit2 od)
    refine ⟨J,t+w+P,fun T l m hm => ?_⟩
    have unit : 2^T*m%3 ≠ 0 := by
      intro z
      exact hm (Nat.mod_eq_zero_of_dvd
        ((unit3 (pow_unit T)).symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero z)))
    obtain ⟨R,i,a,e⟩ := affine_cover o hw g unit (3*(2^t*B)) t (j+k) (by omega) h (t+w)
    have d : q*3^(w+1)*3^(j+k) = D := by
      unfold D J
      rw [Nat.pow_add 3 j k,Nat.add_assoc j,Nat.pow_add 3 j (w+1)]
      ac_rfl
    rw [d] at e
    have f (i : Nat) : EqMod D (2^(P*i)) 1 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Nat.mul_succ,Nat.pow_add]; exact ih.mul p
    have v := (EqMod.refl (2^(t+w))).mul ((f (i/P)).mul (EqMod.refl (2^(i%P))))
    rw [← Nat.pow_add,Nat.div_add_mod,Nat.one_mul,← Nat.pow_add,← Nat.pow_add] at v
    have hi := Nat.mod_lt i hP
    obtain ⟨a',z⟩ := Nat.exists_eq_add_of_le (show t+w+i%P+1 ≤ T by omega)
    have word := (((a.join b).pad (i%P)).odd).pad a'
    rw [← z,Nat.left_distrib,← Nat.mul_assoc 3,Nat.mul_comm 3 (3^w),← Nat.pow_succ] at word
    refine ⟨_,word,?_⟩
    exact ((EqMod.refl _).add v.symm).trans e

theorem true_route (r t : Nat) : Route r t (odds r t) (2^t*run r t) := by
  induction t with
  | zero => simp [run,odds]; exact .start
  | succ t ih =>
    rw [odds_add,run_add,run,run,odds,odds,Nat.add_zero,Nat.pow_succ]
    by_cases h : run r t%2 = 0
    · have e : 2*step (run r t) = run r t := by unfold step; split <;> omega
      rw [h,Nat.add_zero,Nat.mul_assoc,e]
      exact ih.even
    · have e := odd_step (run r t) (by omega)
      rw [show run r t%2 = 1 by omega,Nat.mul_assoc,e,Nat.left_distrib,Nat.mul_one,
        Nat.mul_left_comm (2^t)]
      exact ih.odd

theorem Route.extend (a : Route r t j (2^t*y)) (b : Route y s k B) :
    Route r (t+s) (j+k) (2^t*B) := by
  induction b with
  | start => exact a
  | even _ ih => exact ih.even
  | odd _ ih =>
    rw [Nat.left_distrib,Nat.mul_left_comm (2^t) 3,← Nat.pow_add]
    exact ih.odd

theorem arbitrary_modulus (r d : Nat) (hd : 0 < d) :
    ∃ J L, ∀ T ≥ L, ∀ m : Nat, m%3 ≠ 0 →
      ∃ R, Route r T J R ∧ EqMod (3^J*d) R (2^T*m) := by
  obtain ⟨i,u,ho,rfl⟩ := strip d hd
  obtain ⟨k,q,hq,rfl⟩ := strip3 u (by omega)
  have o : q%2 = 1 := by rw [Nat.mul_mod,odd_pow] at ho; omega
  obtain ⟨j,l,f⟩ := control (run r i) (odds r i+k) o hq
  refine ⟨odds r i+j,i+l,fun T h m u => ?_⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ T by omega)
  obtain ⟨R,a,e⟩ := f t (by omega) m u
  refine ⟨_,(true_route r i).extend a,?_⟩
  obtain ⟨v,w,g⟩ := Nat.mod_eq_mod_iff.mp e
  apply Nat.mod_eq_mod_iff.mpr
  refine ⟨v,w,?_⟩
  have eq : 3^(odds r i+j)*(2^i*(q*3^k)) = 2^i*(3^j*(q*3^(odds r i+k))) := by
    rw [Nat.pow_add,Nat.pow_add]; ac_rfl
  rw [eq,Nat.pow_add 2 i t,Nat.mul_assoc (2^i) (2^t),Nat.mul_left_comm v,
    Nat.mul_left_comm w,← Nat.left_distrib,← Nat.left_distrib,g]

/-- Every arithmetic progression supports inverse paths to every sufficiently
    large target coprime to 3, at every sufficiently large prescribed time,
    with one fixed number of odd steps. -/
theorem fixed_slope (r d : Nat) (hd : 0 < d) :
    ∃ J L H, ∀ T ≥ L, ∀ m ≥ H, m%3 ≠ 0 →
      ∃ z, (∃ i, z = r+d*i) ∧ run z T = m ∧ odds z T = J ∧
        2^T*(m-H) ≤ 3^J*z ∧ 3^J*z ≤ 2^T*m := by
  obtain ⟨J,L,f⟩ := arbitrary_modulus r d hd
  let H := 3^J*(r+1)
  refine ⟨J,L,H,fun T ht m hm u => ?_⟩
  obtain ⟨R,a,e⟩ := f T ht m u
  have up : R ≤ 2^T*H := a.upper
  have lo := a.lower
  have le := Nat.le_trans up (Nat.mul_le_mul_left (2^T) hm)
  obtain ⟨i,h⟩ := (EqMod.diff le).mp e.symm
  rw [Nat.mul_assoc] at h
  have eq : 2^T*m = R+3^J*(d*i) := by omega
  obtain ⟨w,p⟩ := a.solve _ _ eq
  refine ⟨_,⟨i,rfl⟩,w,p,?_,?_⟩
  · rw [Nat.mul_sub,Nat.left_distrib]; omega
  · rw [Nat.left_distrib]; omega

open Forest Windows

-- Rescale a narrower auxiliary interval. The extra H+1 absorbs both
-- the correction in fixed_slope and rounding to an integer.
def base (P Q H N : Nat) := Q*N/P + 1 + H

theorem transport {P Q H N b z m : Nat} (hp : 0 < P) (hq : 0 < Q)
    (margin : (2*b+1)*(P*(1+H)) ≤ N)
    (h : Inside (2*b) (base P Q H N) m)
    (lo : P*(m-H) ≤ Q*z) (hi : Q*z ≤ P*m) : Inside b N z := by
  obtain ⟨l,u⟩ := h
  unfold base at l u
  have a : Q*N ≤ P*(m-H) := by
    exact Nat.le_trans (Nat.le_of_lt (Nat.lt_mul_div_succ (Q*N) hp))
      (Nat.mul_le_mul_left _ (by omega))
  refine ⟨Nat.le_of_mul_le_mul_left (Nat.le_trans a lo) hq,?_⟩
  have t := Nat.mul_le_mul_left (2*b) hi
  have v := Nat.mul_le_mul_left P u
  rw [Nat.mul_left_comm P (2*b),Nat.mul_left_comm P (2*b+1),
    Nat.add_assoc (Q*N/P),Nat.left_distrib P] at v
  have f := Nat.mul_le_mul_left (2*b+1) (Nat.add_le_add_right
    (Nat.mul_div_le (Q*N) P) (P*(1+H)))
  have g := Nat.le_trans t (Nat.le_trans v f)
  rw [Nat.left_distrib (2*b+1),Nat.succ_mul (2*b) (Q*N),Nat.mul_assoc 2,Nat.mul_assoc 2] at g
  have d := Nat.le_trans margin (Nat.le_mul_of_pos_left N hq)
  apply Nat.le_of_mul_le_mul_left _ hq
  rw [Nat.mul_left_comm Q b,Nat.mul_left_comm Q (b+1),Nat.succ_mul]
  omega

theorem shell (m r d b : Nat) (hm : m%3 ≠ 0) (hd : 0 < d) (hb : 0 < b) :
    ∃ C : Nat, 0 < C ∧ ∀ s N : Nat, 0 < s → C*s^4 ≤ N →
      ∃ zs : List Nat, s^3 ≤ zs.length ∧ zs.Nodup ∧
        ∀ z ∈ zs, Inside b N z ∧ (∃ i, z = r+d*i) ∧ Anc z m := by
  classical
  obtain ⟨J,L,H,f⟩ := fixed_slope r d hd
  let P := 2^L
  let Q := 3^J
  have hp : 0 < P := Nat.pow_pos (by decide)
  have hq : 0 < Q := Nat.pow_pos (by decide)
  obtain ⟨A,ha,g⟩ := local_count (2*b) m (by omega) hm
  let C := A*P + (2*b+1)*(P*(1+H))
  have hc : 0 < C := Nat.lt_of_lt_of_le (Nat.mul_pos ha hp) (Nat.le_add_right ..)
  refine ⟨C,hc,fun s N pos large => ?_⟩
  have margin : (2*b+1)*(P*(1+H)) ≤ N :=
    Nat.le_trans (Nat.le_add_left _ (A*P)) (Nat.le_trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos pos)) large)
  have l : A*s^4 ≤ base P Q H N := by
    have q : A*s^4 ≤ Q*N/P := by
      rw [Nat.le_div_iff_mul_le hp,Nat.mul_right_comm]
      apply Nat.le_trans _ (Nat.le_mul_of_pos_left _ hq)
      exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) large
    unfold base; omega
  obtain ⟨ys,len,nd,w⟩ := g _ _ l
  let valid := fun z => Inside b N z ∧ (∃ i, z = r+d*i) ∧ Anc z m
  let zs := (List.range ((b+1)*N+1)).filter (fun z => decide (valid z))
  have sub : ys ⊆ zs.map (fun z => run z L) := by
    intro y hy
    obtain ⟨h,u,a⟩ := w y hy
    have ly : H ≤ y := Nat.le_trans (Nat.le_add_left ..) h.1
    obtain ⟨z,i,e,_,lo,hi⟩ := f L (Nat.le_refl _) y ly u
    have hz := transport hp hq margin h lo hi
    have bnd := Nat.le_trans (Nat.le_mul_of_pos_left z hb) hz.2
    have v : valid z := ⟨hz,i,Anc.trans ⟨_,e⟩ a⟩
    exact List.mem_map.mpr ⟨z,List.mem_filter.mpr
      ⟨List.mem_range.mpr (Nat.lt_succ_of_le bnd),decide_eq_true v⟩,e⟩
  have size := Nat.le_trans len (nd.length_le_of_subset sub)
  rw [List.length_map] at size
  exact ⟨zs,size,List.filter_sublist.nodup List.nodup_range,
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2⟩

-- Both outcomes must be frequent in every proportional window if the
-- conjecture fails. In particular an arbitrary common target cannot
-- capture the whole window, whether or not its own fate is known.
theorem two_basins (bad : ¬ Conjecture) (r d b : Nat) (hd : 0 < d) (hb : 0 < b) :
    ∃ C : Nat, 0 < C ∧ ∀ s N : Nat, 0 < s → C*s^4 ≤ N →
      ∀ p : Prop, ∃ zs : List Nat, s^3 ≤ zs.length ∧ zs.Nodup ∧
        ∀ z ∈ zs, Inside b N z ∧ (∃ i, z = r+d*i) ∧ (ReachesOne z ↔ p) := by
  obtain ⟨j,_,no⟩ := (mixed bad 1 3 0 (by decide)).2
  obtain ⟨A,a,f⟩ := shell 1 r d b (by decide) hd hb
  obtain ⟨B,h,g⟩ := shell (1+3*j) r d b (by omega) hd hb
  refine ⟨A+B,by omega,fun s N pos large p => ?_⟩
  rw [Nat.right_distrib] at large
  by_cases hp : p
  · obtain ⟨xs,l,n,w⟩ := f s N pos (by omega)
    refine ⟨xs,l,n,fun z hz => ?_⟩
    obtain ⟨v,i,t,e⟩ := w _ hz
    exact ⟨v,i,fun _ => hp,fun _ => rewind z t (by rw [e]; exact .one)⟩
  · obtain ⟨xs,l,n,w⟩ := g s N pos (by omega)
    refine ⟨xs,l,n,fun z hz => ?_⟩
    obtain ⟨v,i,t,e⟩ := w _ hz
    exact ⟨v,i,fun h => False.elim (no (e ▸ forward _ t h)),fun h => False.elim (hp h)⟩

def misses (r d b N y T : Nat) : List Nat :=
  (List.range ((b+1)*N+1)).filter fun z =>
    decide (N ≤ z ∧ b*z ≤ (b+1)*N ∧ r ≤ z ∧ (z-r)%d = 0) &&
      !((List.range (T+1)).any fun t => run z t == y)

theorem lower_misses (bad : ¬ Conjecture) (r d b : Nat) (hd : 0 < d) (hb : 0 < b) :
    ∃ C : Nat, 0 < C ∧ ∀ s N : Nat, 0 < s → C*s^4 ≤ N →
      ∀ y T, s^3 ≤ (misses r d b N y T).length := by
  obtain ⟨C,c,f⟩ := two_basins bad r d b hd hb
  refine ⟨C,c,fun s N hs h y T => ?_⟩
  obtain ⟨xs,l,n,w⟩ := f s N hs h (¬ ReachesOne y)
  apply Nat.le_trans l
  apply n.length_le_of_subset
  intro z hz
  obtain ⟨⟨a,g⟩,⟨i,e⟩,u⟩ := w _ hz
  have ne (t : Nat) : run z t ≠ y := by
    intro eq
    have no : ¬ ReachesOne y := fun h => u.mp (rewind z t (eq.symm ▸ h)) h
    exact no (eq ▸ forward z t (u.mpr no))
  have bnd := Nat.le_trans (Nat.le_mul_of_pos_left z hb) g
  have rem : (z-r)%d = 0 := by rw [e,Nat.add_sub_cancel_left,Nat.mul_mod_right]
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (by omega),?_⟩
  simp [a,g,show r ≤ z by omega,rem,ne]

theorem within_run (x T : Nat) (h : hitsWithin x T = true) :
    ∃ t ≤ T, run x t = 1 := by
  induction T generalizing x with
  | zero =>
    simp [hitsWithin] at h
    exact ⟨0,by omega,h⟩
  | succ T ih =>
    simp only [hitsWithin,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with e|e
    · exact ⟨0,by omega,e⟩
    · obtain ⟨i,l,f⟩ := ih _ e
      exact ⟨i+1,by omega,f⟩

/-- At arbitrarily large fifth powers, test only a fixed progression
    in the following window. The common target and time limit may vary.
    The positive direction takes y = 1. -/
theorem coalescence (r d b : Nat) (hd : 0 < d) (hb : 0 < b) :
    Conjecture ↔ ∀ B : Nat, ∃ k ≥ B, ∃ y T,
      (misses r d b (k^5) y T).length < k^3 := by
  constructor
  · intro yes B
    let k := B+1
    have p : 0 < k^5 := Nat.pow_pos (by unfold k; omega)
    obtain ⟨t,f⟩ := clears yes ((b+1)*k^5)
    refine ⟨k,by unfold k; omega,1,t,?_⟩
    have e : misses r d b (k^5) 1 t = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      obtain ⟨l,h⟩ := List.mem_filter.mp hz
      obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp h
      have lo := (of_decide_eq_true a).1
      obtain ⟨i,lt,w⟩ := within_run _ _ (f t (Nat.le_refl _) z (by omega)
        (Nat.le_of_lt_succ (List.mem_range.mp l)))
      have hit : ((List.range (t+1)).any fun j => run z j == 1) = true :=
        List.any_eq_true.mpr ⟨i,List.mem_range.mpr (by omega),by simp [w]⟩
      simp [hit] at c
    rw [e,List.length_nil]
    exact Nat.pow_pos (by unfold k; omega)
  · intro tests
    apply Classical.byContradiction
    intro bad
    obtain ⟨C,c,f⟩ := lower_misses bad r d b hd hb
    obtain ⟨k,l,y,T,w⟩ := tests C
    have h : C*k^4 ≤ k^5 := by
      rw [Nat.pow_succ k 4,Nat.mul_comm C]
      exact Nat.mul_le_mul_left _ l
    exact Nat.not_lt_of_ge (f k _ (by omega) h y T) w

end Collatz.Routes
