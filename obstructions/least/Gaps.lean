import obstructions.neighbors.Translate

/-!
Test descent from a pair to an earlier pair. Starts y smaller than X-2
may follow either member of (X-2,X-1) to a meeting, with separate times.
-/
namespace Collatz.Gaps

-- A first even step costs a factor of three up to one unit of rounding.
theorem ceiling (y s : Nat) :
    2^s*(run y s+1) = 3^s*(y+1) ∨
    3*(2^s*(run y s+1)) ≤ 3^s*(y+2) := by
  induction s generalizing y with
  | zero => left; simp [run]
  | succ s ih =>
    have h := ih (step y)
    rw [run,Nat.pow_succ',Nat.mul_assoc,Nat.pow_succ',Nat.mul_assoc 3,Nat.mul_assoc 3]
    have w : 2*(step y+2) ≤ 3*(y+2) := by unfold step; split <;> omega
    have e := Nat.mul_le_mul_left (3^s) w
    rw [Nat.mul_left_comm,Nat.mul_left_comm _ 3] at e
    rcases h with h|h
    · rw [h]
      by_cases p : y%2 = 0
      · right
        have r : 2*(step y+1) = y+2 := by unfold step; split <;> omega
        rw [← Nat.mul_left_comm (3^s) 2,r]
        exact Nat.le_refl _
      left
      have r : 2*(step y+1) = 3*(y+1) := by unfold step; split <;> omega
      rw [← Nat.mul_left_comm (3^s) 2,r,Nat.mul_left_comm (3^s) 3]
    · right; omega

theorem rise {X K : Nat} (h : 2^K ∣ X) (p : 0 < X) (t : Nat) (l : t ≤ K) :
    2^t*(run (X-1) t+1) = 3^t*X := by
  obtain ⟨m,e⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 l) h
  have v : 0 < m := Nat.pos_of_mul_pos_left (e ▸ p : 0 < 2^t*m)
  rw [e,(climb _ _ v).1,Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) v),
    Nat.mul_left_comm]

theorem half_rise {X K : Nat} (h : 2^K ∣ X) (p : 2 ≤ X) (t : Nat) (l : t+1 ≤ K) :
    2^(t+1)*(run (X-2) (t+1)+1) = 3^t*X := by
  obtain ⟨m,e⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 2 l) h
  rw [Nat.pow_succ',Nat.mul_assoc] at e
  have v : 0 < m := by by_cases r : m = 0 <;> simp_all <;> omega
  rw [run,show step (X-2) = 2^t*m-1 by unfold step; split <;> omega,
    (climb _ _ v).1,Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) v),
    Nat.pow_succ',Nat.mul_assoc,e,Nat.mul_left_comm (2^t),Nat.mul_left_comm (3^t) 2]

def Early (X K y : Nat) := ∃ s t : Nat, s ≤ t ∧ t ≤ K ∧
  (run y s = run (X-2) t ∨ run y s = run (X-1) t)

theorem classify {X K y : Nat} (h : 2^K ∣ X) (p : y+2 < X) (hit : Early X K y) :
    3*(y+1) = X ∨ 2*(y+1) = X ∨ 4*(y+1) = 3*X := by
  obtain ⟨s,t,le,l,g⟩ := hit
  have eq : ∃ c : Nat, (c = 1 ∨ c = 3) ∧ c*(2^t*(run y s+1)) = 3^t*X := by
    rcases g with g|g
    · cases t with
      | zero => have : s = 0 := by omega
                simp [this,run] at g; omega
      | succ t =>
        refine ⟨3,.inr rfl,?_⟩
        rw [g,half_rise h (by omega) t l,Nat.pow_succ',Nat.mul_assoc]
    · exact ⟨1,.inl rfl,by rw [Nat.one_mul,g,rise h (by omega) _ l]⟩
  obtain ⟨c,hc,e⟩ := eq
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_comm (2^s),Nat.mul_assoc (2^d),Nat.mul_assoc (3^s)] at e
  have u := Nat.pow_le_pow_left (by decide : 2 ≤ 3) d
  have v := Nat.mul_lt_mul_of_pos_left p (Nat.pow_pos (by decide : 0 < 2) (n:=d))
  have w := Nat.mul_le_mul_right X u
  have q : c*(2^d*(y+1)) = 3^d*X := by
    rcases ceiling y s with a|a
    · rw [a,Nat.mul_left_comm (2^d),Nat.mul_left_comm c] at e
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) e
    have r := Nat.mul_le_mul_left (2^d) a
    rw [Nat.mul_left_comm,Nat.mul_left_comm _ (3^s)] at r
    have big := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le v w)
      (Nat.pow_pos (by decide : 0 < 3) (n:=s))
    rcases hc with rfl|rfl <;> omega
  have z := Nat.mul_lt_mul_of_pos_left (show y+1 < X by omega)
    (Nat.pow_pos (by decide : 0 < 2) (n:=d))
  have cc : c = 3 := by rcases hc with rfl|rfl <;> omega
  subst c
  match d with
  | 0 => simp at q; omega
  | 1 => omega
  | 2 => omega
  | j+3 =>
    have b : 3*2^(j+3) ≤ 3^(j+3) := by
      rw [Nat.pow_add,Nat.pow_add]
      have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) j
      omega
    have a := Nat.mul_le_mul_right X b
    rw [Nat.mul_assoc] at a
    omega

theorem no_early_pair {X K y : Nat} (h : 2^K ∣ X) (big : 6 < X) (p : y+3 < X) :
    ¬ (Early X K y ∧ Early X K (y+1)) := by
  rintro ⟨a,b⟩
  have := classify h (by omega) a
  have := classify h (by omega) b
  omega

-- Even inverse steps into a value 2 mod 3 are forced to come in pairs
-- when followed further backwards. This much growth exceeds our budget.
theorem peel {X K y t d z : Nat} (h : 2^K ∣ X) (p : y+2 < X) (big : 64 ≤ X)
    (l : t+2 ≤ K) (small : d ≤ 2) (side : z = X-2 ∨ z = X-1)
    (hit : run y (t+d+2) = run z (t+2)) :
    run y (t+d+1) = run z (t+1) := by
  have a : run z (t+1)%2 = 1 := by
    rcases side with rfl|rfl
    · obtain ⟨m,e⟩ := h
      cases K with
      | zero => omega
      | succ k =>
        rw [Nat.pow_succ',Nat.mul_assoc] at e
        have pm : 0 < m := by by_cases r : m = 0 <;> simp_all <;> omega
        rw [run,show step (X-2) = 2^k*m-1 by unfold step; split <;> omega]
        exact Progressions.all_odd _ _ _ pm (by omega)
    · obtain ⟨m,e⟩ := h
      have pm : 0 < m := by by_cases r : m = 0 <;> simp_all <;> omega
      rw [e]
      exact Progressions.all_odd _ _ _ pm (by omega)
  have f : 2*(run z (t+2)) = 3*run z (t+1)+1 := by
    rw [run_add z (t+1) 1,run,run,Progressions.odd_step _ a]
  have g : step (run y (t+d+1)) = run z (t+2) := by
    rw [run_add y (t+d+1) 1,run,run] at hit
    exact hit
  by_cases b : run y (t+d+1)%2 = 1
  · have := Progressions.odd_step _ b
    omega
  have eq : run y (t+d) = 4*run z (t+2) := by
    have q : step (run y (t+d)) = run y (t+d+1) := by
      rw [run_add y (t+d) 1,run,run]
    unfold step at g q
    split at g <;> split at q <;> omega
  have lower : 3^(t+1)*X ≤ 2^(t+2)*(run z (t+2)+1) := by
    rcases side with rfl|rfl
    · exact Nat.le_of_eq (half_rise h (by omega) _ l).symm
    rw [rise h (by omega) _ l,Nat.pow_succ 3 (t+1),Nat.mul_right_comm]
    omega
  have upper : 2^(t+d)*(run y (t+d)+1) ≤ 3^(t+d)*X := by
    have w := Nat.mul_le_mul_left (3^(t+d)) (Nat.le_of_lt p)
    have v := Nat.mul_le_mul_left (3^(t+d)) (show y+1 ≤ X by omega)
    rcases ceiling y (t+d) with r|r <;> omega
  rw [eq,Nat.pow_add,Nat.pow_add, Nat.mul_assoc,Nat.mul_assoc (3^t),
    Nat.mul_left_comm (2^t),Nat.mul_left_comm (3^t),Nat.mul_add (2^t),Nat.mul_left_comm (2^t),Nat.mul_one] at upper
  rw [Nat.pow_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_assoc (2^t),
    Nat.mul_left_comm (2^t),Nat.mul_left_comm (3^t),Nat.mul_add (2^t),Nat.mul_one] at lower
  have := Nat.pow_le_pow_left (by decide : 2 ≤ 3) t
  have w := Nat.mul_le_mul_left (3^t) big
  rw [Nat.mul_comm _ 64] at w
  have := Nat.pow_pos (by decide : 0 < 2) (n:=t)
  match d with
  | 0 | 1 | 2 => omega

def Late (X K y : Nat) := ∃ s t : Nat, s ≤ t+2 ∧ t ≤ K ∧
  (run y s = run (X-2) t ∨ run y s = run (X-1) t)

def Extra (X y : Nat) :=
  3*y+5 = 2*X ∨ 9*y+13 = 4*X

theorem longer {X K y z : Nat} (h : 2^K ∣ X) (p : y+2 < X) (big : 64 ≤ X)
    (side : z = X-2 ∨ z = X-1) (u : X%3 ≠ 0)
    (t d : Nat) (l : t ≤ K) (small : d = 1 ∨ d = 2)
    (hit : run y (t+d) = run z t) : Extra X y := by
  induction t with
  | zero =>
    unfold Extra
    rcases side with rfl|rfl <;> rcases small with rfl|rfl <;>
      simp only [run,step] at hit <;> repeat' first | omega | split at hit
  | succ t ih =>
    cases t with
    | zero =>
      have ev : X%2 = 0 := Nat.mod_eq_zero_of_dvd
        (Nat.dvd_trans (Nat.pow_dvd_pow 2 l) h)
      unfold Extra
      rcases side with rfl|rfl <;> rcases small with rfl|rfl <;>
        simp only [run,step] at hit <;> repeat' first | omega | split at hit
    | succ t =>
      rw [show t+1+1+d = t+d+2 by omega] at hit
      apply ih (by omega)
      rw [show t+1+d = t+d+1 by omega]
      exact peel h p big l (by omega) side hit

theorem possibilities {X K y : Nat} (h : 2^K ∣ X) (p : y+2 < X) (big : 64 ≤ X)
    (u : X%3 ≠ 0) (hit : Late X K y) :
    2*(y+1) = X ∨ 4*(y+1) = 3*X ∨ Extra X y := by
  obtain ⟨s,t,le,l,g⟩ := hit
  by_cases e : s ≤ t
  · have := classify h p ⟨s,t,e,l,g⟩
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge e)
  right; right
  rcases g with w|w
  · exact longer h p big (.inl rfl) u t d l (by omega) w
  · exact longer h p big (.inr rfl) u t d l (by omega) w

theorem no_late_pair {X K y : Nat} (h : 2^K ∣ X) (big : 64 ≤ X) (p : y+3 < X)
    (u : X%3 ≠ 0) : ¬ (Late X K y ∧ Late X K (y+1)) := by
  rintro ⟨a,b⟩
  have f := possibilities h (by omega) big u a
  have g := possibilities h (by omega) big u b
  unfold Extra at f g
  omega

def CanDescend (X K budget : Nat) :=
  ∃ y, 0 < y ∧ y+2 < X ∧ ∀ i ≤ 1, ∃ s t : Nat, s ≤ t+budget ∧ t ≤ K ∧
    (run (y+i) s = run (X-2) t ∨ run (y+i) s = run (X-1) t)

theorem two_extra_iff {X K : Nat} (h : 2^K ∣ X) (big : 64 ≤ X) (k : 1 ≤ K) :
    CanDescend X K 2 ↔ X%3 = 0 := by
  constructor
  · rintro ⟨y,_,p,f⟩
    by_cases u : X%3 = 0
    · exact u
    have a : Late X K y := f 0 (by decide)
    have w := possibilities h p big u a
    unfold Extra at w
    exact (no_late_pair h big (by omega : y+3 < X) u ⟨a,f 1 (by decide)⟩).elim
  · intro u
    have ev : X%2 = 0 := Nat.mod_eq_zero_of_dvd
      (Nat.dvd_trans (Nat.pow_dvd_pow 2 k) h)
    refine ⟨2*(X/3)-2,by omega,by omega,fun i hi => ?_⟩
    match i with
    | 0 =>
      refine ⟨2,1,by decide,k,.inl ?_⟩
      simp only [run,step]
      split <;> split <;> split <;> omega
    | 1 =>
      refine ⟨1,0,by decide,by omega,.inr ?_⟩
      simp only [run,step]; split <;> omega

theorem three_extra {X K : Nat} (h : 2^K ∣ X) (big : 64 ≤ X) (k : 3 ≤ K)
    (u : X%9 = 1) : CanDescend X K 3 := by
  have ev : X%8 = 0 := Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 k) h)
  have f : X = 64 + 72*(X/72) := by omega
  let j := X/72
  refine ⟨54+64*j,by omega,by unfold j; omega,fun i hi => ?_⟩
  have eq : X-2 = 62+72*j := by unfold j; omega
  rw [eq]
  match i with
  | 0 =>
    refine ⟨3,0,by decide,by omega,.inl ?_⟩
    rw [show 54+64*j+0 = 54+2^3*(8*j) by omega,affine]
    change 62+3^2*(8*j) = 62+72*j
    omega
  | 1 =>
    refine ⟨5,2,by decide,by omega,.inl ?_⟩
    rw [show 54+64*j+1 = 55+2^5*(2*j) by omega,
      show 62+72*j = 62+2^2*(18*j) by omega,affine,affine]
    change 47+3^3*(2*j) = 47+3^1*(18*j)
    omega

end Collatz.Gaps
