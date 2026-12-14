import Collatz.Powers

namespace Collatz.ScaledGap

variable {S P Q B T n t a d : Nat}

def digit (S u p q x : Nat) :=
  x^2 * 3^(q%2) / (S * 2^(p%2)) + u

/-- Process the most significant bits first, evaluating the rounded
integer before the next step. -/
def scan (S u p q n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => x)
    (fun j f x =>
      Nat.casesOn (digit S u (Nat.shiftRight p j) (Nat.shiftRight q j) x)
        (f 0) (fun y => f (y+1))) n

private theorem strict (f : Nat → Nat) (x : Nat) :
    Nat.casesOn x (f 0) (fun y => f (y+1)) = f x := by
  induction x with
  | zero => rfl
  | succ x ih => rfl

private theorem unroll (S u p q n x : Nat) :
    scan S u p q (n+1) x =
      scan S u p q n (digit S u (Nat.shiftRight p n) (Nat.shiftRight q n) x) :=
  strict (scan S u p q n) _

def unit := (2^32)^80


private theorem split_pow (b i : Nat) :
    b^i = b^(i%2)*(b^(i/2))^2 := by
  rw [← Nat.pow_mul,Nat.mul_comm (i/2),← Nat.pow_add,Nat.mod_add_div]

private theorem left_step (s : 0 < S) (p q x : Nat)
    (h : x*2^(p/2) ≤ S*3^(q/2)) : digit S 0 p q x * 2^p ≤ S*3^q := by
  have b : digit S 0 p q x * (S*2^(p%2)) ≤ x^2*3^(q%2) :=
    Nat.div_mul_le_self _ _
  apply Nat.le_of_mul_le_mul_left _ s
  rw [split_pow 2 p,split_pow 3 q]
  calc
    _ = (digit S 0 p q x * (S*2^(p%2))) * (2^(p/2))^2 := by ac_rfl
    _ ≤ (x^2*3^(q%2)) * (2^(p/2))^2 := Nat.mul_le_mul_right _ b
    _ = (x*2^(p/2))^2 * 3^(q%2) := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ (S*3^(q/2))^2 * 3^(q%2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
    _ = _ := by rw [Nat.mul_pow,Nat.pow_two S]; ac_rfl

private theorem right_step (s : 0 < S) (p q x : Nat)
    (h : S*3^(q/2) ≤ x*2^(p/2)) : S*3^q ≤ digit S 1 p q x * 2^p := by
  have b : x^2*3^(q%2) ≤ S*2^(p%2) * digit S 1 p q x :=
    Nat.le_of_lt (Nat.lt_mul_div_succ _ (Nat.mul_pos s (Nat.pow_pos (by decide))))
  apply Nat.le_of_mul_le_mul_left _ s
  rw [split_pow 2 p,split_pow 3 q]
  calc
    _ = (S*3^(q/2))^2 * 3^(q%2) := by rw [Nat.mul_pow,Nat.pow_two S]; ac_rfl
    _ ≤ (x*2^(p/2))^2 * 3^(q%2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
    _ = (x^2*3^(q%2)) * (2^(p/2))^2 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ (S*2^(p%2) * digit S 1 p q x) * (2^(p/2))^2 := Nat.mul_le_mul_right _ b
    _ = _ := by ac_rfl

theorem enclosure (s : 0 < S) (p q n : Nat)
    (hp : Nat.shiftRight p n = 0) (hq : Nat.shiftRight q n = 0) :
    scan S 0 p q n S * 2^p ≤ S*3^q ∧ S*3^q ≤ scan S 1 p q n S * 2^p := by
  have aux (k x y : Nat) (a : x*2^(Nat.shiftRight p k) ≤ S*3^(Nat.shiftRight q k))
      (b : S*3^(Nat.shiftRight q k) ≤ y*2^(Nat.shiftRight p k)) :
      scan S 0 p q k x * 2^p ≤ S*3^q ∧ S*3^q ≤ scan S 1 p q k y * 2^p := by
    induction k generalizing x y with
    | zero =>
      have z (i : Nat) : Nat.shiftRight i 0 = i := Nat.shiftRight_zero
      rw [z,z] at a b
      exact ⟨a,b⟩
    | succ k ih =>
      have r (i : Nat) : Nat.shiftRight i (k+1) = Nat.shiftRight i k / 2 := Nat.shiftRight_succ i k
      rw [r,r] at a b
      rw [unroll,unroll]
      exact ih _ _ (left_step s _ _ x a) (right_step s _ _ y b)
  exact aux n S S (by rw [hp,hq]; omega) (by rw [hp,hq]; omega)

def Check (n P Q B T : Nat) :=
  Nat.shiftRight P n = 0 ∧ Nat.shiftRight Q n = 0 ∧
  2*T*unit ≤ (2*T+1)*scan unit 0 P Q n unit ∧
  (B+1)*scan unit 1 P Q n unit ≤ B*unit

theorem bounds (c : Check n P Q B T) :
    2*T*2^P ≤ (2*T+1)*3^Q ∧ (B+1)*3^Q ≤ B*2^P := by
  have s : 0 < unit := by unfold unit; decide
  obtain ⟨p,q,l,r⟩ := c
  obtain ⟨u,v⟩ := enclosure s P Q n p q
  refine ⟨?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ s
    calc
      _ = 2*T*unit * 2^P := by ac_rfl
      _ ≤ ((2*T+1)*scan unit 0 P Q n unit) * 2^P := Nat.mul_le_mul_right _ l
      _ = (2*T+1)*(scan unit 0 P Q n unit * 2^P) := Nat.mul_assoc ..
      _ ≤ (2*T+1)*(unit*3^Q) := Nat.mul_le_mul_left _ u
      _ = _ := by ac_rfl
  apply Nat.le_of_mul_le_mul_left _ s
  calc
    _ = (B+1)*(unit*3^Q) := by ac_rfl
    _ ≤ (B+1)*(scan unit 1 P Q n unit * 2^P) := Nat.mul_le_mul_left _ v
    _ = (B+1)*scan unit 1 P Q n unit * 2^P := (Nat.mul_assoc ..).symm
    _ ≤ B*unit*2^P := Nat.mul_le_mul_right _ r
    _ = _ := by ac_rfl


private theorem order (p : 0 < P) (pt : 0 < t) (ht : t ≤ T)
    (u : 2*T*2^P ≤ (2*T+1)*3^Q) (l : 3^a < 2^t) :
    a*P ≤ Q*t := by
  have v : Windows.Close (2*1*t) (3^Q) (2^P) := by
    unfold Windows.Close
    rw [Nat.mul_one]
    rw [Nat.add_mul,Nat.one_mul] at u
    rw [Nat.add_mul,Nat.one_mul]
    have w := Nat.mul_le_mul_right (2^P-3^Q) (show 2*t ≤ 2*T by omega)
    rw [Nat.mul_sub,Nat.mul_sub] at w
    have pos : 0 < 3^Q := Nat.pow_pos (by decide)
    omega
  have g := NearReturn.repeat_close (by decide : 0 < 1) pt v
  unfold Windows.Close at g
  rw [Nat.one_mul,← Nat.pow_mul,← Nat.pow_mul] at g
  apply Nat.le_of_not_gt
  intro bad
  have e := Nat.pow_le_pow_right (by decide : 0 < 3) (show Q*t+1 ≤ a*P by omega)
  rw [Nat.pow_succ] at e
  have h := Nat.pow_lt_pow_left l (Nat.ne_of_gt p)
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm t P] at h
  omega

private theorem bernoulli {X Y : Nat} (b : 0 < B) (h : (B+1)*Y ≤ B*X) (i : Nat) :
    (B+i)*Y^i ≤ B*X^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    apply Nat.le_of_mul_le_mul_left _ b
    rw [Nat.pow_succ,Nat.pow_succ]
    calc
      _ = (B*(B+(i+1)))*(Y^i*Y) := by ac_rfl
      _ ≤ ((B+i)*(B+1))*(Y^i*Y) := by
        apply Nat.mul_le_mul_right
        rw [← Nat.add_assoc,Nat.mul_succ,Nat.mul_succ,Nat.mul_comm B (B+i)]
        omega
      _ = ((B+i)*Y^i)*((B+1)*Y) := by ac_rfl
      _ ≤ (B*X^i)*(B*X) := Nat.mul_le_mul ih h
      _ = _ := by ac_rfl

private theorem difference {X Y : Nat} (e : Y+d = X) (i : Nat) :
    X^i*X ≤ Y^i*X + i*d*X^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have w := Nat.mul_le_mul_left (i*d*X^i) (show Y ≤ X by omega)
    calc
      _ = X^i*X*(Y+d) := by rw [e,Nat.pow_succ]
      _ = X^i*X*Y + X^i*X*d := Nat.mul_add ..
      _ ≤ (Y^i*X + i*d*X^i)*Y + X^i*X*d :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ ≤ Y^i*X*Y + i*d*X^i*X + X^i*X*d := by
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (Nat.add_le_add_left w _) _
      _ = _ := by
        rw [Nat.pow_succ,Nat.pow_succ,Nat.succ_mul,Nat.add_mul,Nat.add_assoc,
          Nat.mul_right_comm (Y^i),Nat.mul_assoc (i*d),Nat.mul_comm (X^i*X) d]

theorem power_gap (c : Check n P Q B T) (p : 0 < P) (b : 0 < B)
    (pt : 0 < t) (ht : t ≤ T) (pd : 0 < d) (e : 3^a+d = 2^t) :
    t*2^t ≤ P*(B+T)*d := by
  obtain ⟨l,r⟩ := bounds c
  have h := order p pt ht l (show 3^a < 2^t by omega)
  have f := bernoulli b r t
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm P t] at f
  have g := Nat.le_trans (Nat.mul_le_mul_left (B+t)
    (Nat.pow_le_pow_right (by decide : 0 < 3) h)) f
  rw [Nat.pow_mul,Nat.pow_mul 2] at g
  have u := Nat.mul_le_mul_right (2^t) g
  have v := Nat.mul_le_mul_left (B+t) (difference e P)
  rw [Nat.mul_add,← Nat.mul_assoc (B+t) ((3^a)^P),Nat.add_mul B t ((2^t)^P * 2^t),
    ← Nat.mul_assoc B,← Nat.mul_assoc t] at v
  have w : t*(2^t)^P*2^t ≤ (B+t)*(P*d*(2^t)^P) := by omega
  apply Nat.le_trans _ (Nat.mul_le_mul_right d (Nat.mul_le_mul_left P
    (Nat.add_le_add_left ht B)))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2)) :
    0 < (2^t)^P)
  calc
    _ = t*(2^t)^P*2^t := by ac_rfl
    _ ≤ _ := w
    _ = _ := by ac_rfl


private theorem band {q i j : Nat} (l : i ≤ q-1) (h : q ≤ j)
    (c : Check n P Q B T) (p : 0 < P) (b : 0 < B)
    (z : 22001*16^j ≤ T) (v : P*(B+T) ≤ 3*max (2^41) ((2^65)^i))
    (pt : 0 < t) (ht : t ≤ 22001*16^q) (pd : 0 < d) (e : 3^a+d = 2^t) :
    t*2^t ≤ 3*(max (2^41) (2^(65*(q-1))))*d := by
  have w := Nat.le_trans ht (Nat.le_trans
    (Nat.mul_le_mul_left 22001 (Nat.pow_le_pow_right (by decide) h)) z)
  apply Nat.le_trans (power_gap c p b pt w pd e)
  apply Nat.mul_le_mul_right
  apply Nat.le_trans v
  apply Nat.mul_le_mul_left
  rw [← Nat.pow_mul]
  have u := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 65 l)
  omega

private theorem ceiling (k : Nat) : 22001*16^(k*2) ≤ 22001*(16^k)^2 := by
  rw [Nat.pow_mul]
  exact Nat.le_refl _


private def p0 : Nat := 301994
private def q0 : Nat := 190537
private def b0 : Nat := 15502073
private def t0 : Nat := 352016

private theorem lower0 : 2*t0*unit ≤ (2*t0+1)*scan unit 0 p0 q0 19 unit := by
  decide

private theorem upper0 : (b0+1)*scan unit 1 p0 q0 19 unit ≤ b0*unit := by
  decide

private theorem band0 {q : Nat} (_l : 0 ≤ q) (h : q ≤ 1)
    (pt : 0 < t) (ht : t ≤ 22001*16^q) (pd : 0 < d) (e : 3^a+d = 2^t) :
    t*2^t ≤ 3*(max (2^41) (2^(65*(q-1))))*d := by
  have c : Check 19 p0 q0 b0 t0 :=
    ⟨by decide,by decide,lower0,upper0⟩
  exact band (i:=0) (by omega) h c (by decide) (by decide)
    (by decide) (by decide) pt ht pd e

private def p1 : Nat := 630138897
private def q1 : Nat := 397573379
private def b1 : Nat := 9447912336
private def t1 : Nat := 1441857536

private theorem lower1 : 2*t1*unit ≤ (2*t1+1)*scan unit 0 p1 q1 30 unit := by
  decide

private theorem upper1 : (b1+1)*scan unit 1 p1 q1 30 unit ≤ b1*unit := by
  decide

private theorem band1 {q : Nat} (l : 2 ≤ q) (h : q ≤ 4)
    (pt : 0 < t) (ht : t ≤ 22001*16^q) (pd : 0 < d) (e : 3^a+d = 2^t) :
    t*2^t ≤ 3*(max (2^41) (2^(65*(q-1))))*d := by
  have c : Check 30 p1 q1 b1 t1 :=
    ⟨by decide,by decide,lower1,upper1⟩
  exact band (i:=1) (by omega) h c (by decide) (by decide)
    (by decide) (by decide) pt ht pd e

private def p2 : Nat := 7354673373747273033
private def q2 : Nat := 4640282259296926456
private def b2 : Nat := 37080310958026922013
private def t2 : Nat := 6192730962611142656

private theorem lower2 : 2*t2*unit ≤ (2*t2+1)*scan unit 0 p2 q2 63 unit := by
  decide

private theorem upper2 : (b2+1)*scan unit 1 p2 q2 63 unit ≤ b2*unit := by
  decide

private theorem band2 {q : Nat} (l : 5 ≤ q) (h : q ≤ 12)
    (pt : 0 < t) (ht : t ≤ 22001*16^q) (pd : 0 < d) (e : 3^a+d = 2^t) :
    t*2^t ≤ 3*(max (2^41) (2^(65*(q-1))))*d := by
  have c : Check 63 p2 q2 b2 t2 :=
    ⟨by decide,by decide,lower2,upper2⟩
  exact band (i:=4) (by omega) h c (by decide) (by decide)
    (by decide) (by decide) pt ht pd e

private def p3 : Nat := 125181067358896039437195647449881601337555041276309079
private def q3 : Nat := 78980459980560292441086109109037320391696445886047415
private def b3 : Nat := 121767533742143892108391842273246670464554482723252017
private def t3 : Nat := 32154497522917195103399270004590942715450171878014976

private theorem lower3 : 2*t3*unit ≤ (2*t3+1)*scan unit 0 p3 q3 177 unit := by
  decide

private theorem upper3 : (b3+1)*scan unit 1 p3 q3 177 unit ≤ b3*unit := by
  decide

private theorem band3 {q : Nat} (l : 13 ≤ q) (h : q ≤ 40)
    (pt : 0 < t) (ht : t ≤ 22001*16^q) (pd : 0 < d) (e : 3^a+d = 2^t) :
    t*2^t ≤ 3*(max (2^41) (2^(65*(q-1))))*d := by
  have c : Check 177 p3 q3 b3 t3 :=
    ⟨by decide,by decide,lower3,upper3⟩
  exact band (i:=12) (by omega) h c (by decide) (by decide)
    (by decide) (by decide) pt ht pd e

private def p4 : Nat := 413186729331250474465803315802026079516447774292494108247845868582828999689624622507683940077029871243587662701055621066096240203801122454167222314375251128452835434794833216827527631637118169930581929975397272384723826052411108104256156907339842565370166789721150021922424423275330703567472412182893624016405439144502951342207079840989575520144714260438937665784895261503
private def q4 : Nat := 260691801315962346423014495983877964308741344509301379327475694652298938042061671867626200747433411983258518640307607623435312783220708666502410251679057820807762307993541422263990272095519462285354620034172948579814442443609418930431965066721262031763778091668388984797024833062777065390475006741138508056829934239028365837554742044885624236691286722991055029209366168240
private def b4 : Nat := 218967736910468361964303615085289135162612588079125393235995796728525130536959198652474054118698177663283048327602323063486158132072032015136212706112222488863903825490027912632118079060449758629777157661284566627855121288182088025690589340199954779409542829747944667619897693317951194818587181981864564539301563432156375295354774526996654771538634489741311030227263933877
private def t4 : Nat := 24826594362650977851677106286811809924660718752538075264978317685400056361648760119123250859457265785796915795697479640215496752190276066293241637046184477347011214434625352851150854055745141655539953295968414114356647455725096846176213173234997742982316607291394836854584078729858725516340107295803357979482932095689078620487149000067201200062761085082923092314251329536

private theorem lower4 : 2*t4*unit ≤ (2*t4+1)*scan unit 0 p4 q4 1235 unit := by
  decide

private theorem upper4 : (b4+1)*scan unit 1 p4 q4 1235 unit ≤ b4*unit := by
  decide

private theorem band4 {q : Nat} (l : 41 ≤ q) (h : q ≤ 304)
    (pt : 0 < t) (ht : t ≤ 22001*16^q) (pd : 0 < d) (e : 3^a+d = 2^t) :
    t*2^t ≤ 3*(max (2^41) (2^(65*(q-1))))*d := by
  have c : Check 1235 p4 q4 b4 t4 :=
    ⟨by decide,by decide,lower4,upper4⟩
  exact band (i:=40) (j:=152*2) (by omega) (by omega) c (by decide) (by decide)
    (Nat.le_trans (ceiling 152) (by decide)) (by decide) pt ht pd e

/-- The arithmetic input to the four-label strip estimate, with the
same quantifiers and truncated subtraction at q = 0. -/
theorem finite_gap :
    ∀ q t a d : Nat, q ≤ 304 → 0 < t → t ≤ 22001*16^q → a ≤ t →
      0 < d → 3^a+d = 2^t →
      t*2^t ≤ 3*(max (2^41) (2^(65*(q-1))))*d := by
  intro q t a d l pt ht _ pd e
  by_cases u : q ≤ 1
  · exact band0 (Nat.zero_le q) u pt ht pd e
  by_cases v : q ≤ 4
  · exact band1 (by omega) v pt ht pd e
  by_cases w : q ≤ 12
  · exact band2 (by omega) w pt ht pd e
  by_cases z : q ≤ 40
  · exact band3 (by omega) z pt ht pd e
  exact band4 (by omega) l pt ht pd e

/-- A period satisfying the stated coding and charge bounds must exceed
the entire certified range. Neither bound uses a logarithm estimate. -/
theorem long_period {m : Nat} (large : 2^41 < m)
    (period : ∀ q, m ≤ 2^(65*q) → t ≤ 22001*16^q)
    (pt : 0 < t) (ha : a ≤ t) (pd : 0 < d) (w : 3^a+d = 2^t)
    (z : 3*m*d ≤ t*2^t) : 22001*16^304 < t := by
  have cut (q : Nat) (l : q ≤ 304) (h : t ≤ 22001*16^q) :
      3*m ≤ 3*(max (2^41) (2^(65*(q-1)))) := by
    have b := finite_gap q t a d l pt h ha pd w
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans z b) pd
  have aux (q : Nat) (l : q ≤ 304) (h : t ≤ 22001*16^q) : False := by
    induction q with
    | zero =>
      have u := cut 0 l h
      omega
    | succ q ih =>
      have u := cut (q+1) l h
      rw [Nat.add_sub_cancel] at u
      have low : m ≤ 2^(65*q) := by omega
      exact ih (by omega) (period q low)
  exact Nat.lt_of_not_ge (aux 304 (Nat.le_refl _))

end Collatz.ScaledGap
