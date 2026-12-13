import Collatz.Combined

/-! The counting form of A5: for one b, every prefix of length t/8 starts
the parity words of at least 2^(t/8)/(5gt) distinct starting values on
primitive T_b cycles above L·b. -/
namespace Collatz.Combined
open Progressions Family PairSums

/-- The start and the translation determine the parity word. -/
theorem trace_word {b x y y' : Nat} :
    ∀ (w w' : List Bool), w.length = w'.length → trace b x w y → trace b x w' y' → w = w' := by
  intro w
  induction w generalizing x with
  | nil => intro w' l _ _; cases w' <;> simp_all
  | cons h w ih =>
    intro w' l t t'
    cases w' with
    | nil => simp at l
    | cons h' w' =>
      simp only [List.length_cons, Nat.succ.injEq] at l
      obtain ⟨p, r⟩ := t
      obtain ⟨p', r'⟩ := t'
      have : h = h' := by cases h <;> cases h' <;> simp_all
      rw [this, ih w' l r r']

theorem pairs_inj : ∀ {w w' : List Bool}, pairs w = pairs w' → w = w'
  | [], [], _ => rfl
  | [], _::_, e => by simp [pairs] at e
  | _::_, [], e => by simp [pairs] at e
  | b::w, c::w', e => by
    simp only [pairs, List.cons.injEq] at e
    rw [e.2.1, pairs_inj e.2.2]

theorem word_inj {p w w' : List Bool} {o z : Nat} (l : w.length = w'.length)
    (e : word p w o z = word p w' o z) : w = w' := by
  unfold word at e
  have l2 : (pairs w).length = (pairs w').length := by
    have (v : List Bool) : (pairs v).length = 2*v.length := by
      induction v with
      | nil => rfl
      | cons b v ih => simp [pairs, ih]; omega
    rw [this, this, l]
  have e1 := List.append_inj_left' e rfl
  have e2 := List.append_inj_left' e1 rfl
  exact pairs_inj (List.append_cancel_left e2)

/-- The counting sieve: many pair choices pass, as a duplicate-free list. -/
def SieveCount (g : Nat) : Prop :=
  ∃ T, ∀ t D (p : List Bool) (o z : Nat), T ≤ t → p.length = t/8 →
    p.length+2*(t/8)+o+z = t → D < 2^t → D.Coprime 6 → g ∣ D →
    ∃ W : List (List Bool), W.Nodup ∧ 2^(t/8) ≤ 5*g*t*W.length ∧
      ∀ w ∈ W, w.length = t/8 ∧ g ∣ Family.correction (word p w o z) ∧
        (Family.correction (word p w o z)/g).Coprime (D/g)

theorem sieve_of_count {g : Nat} (h : SieveCount g) : Sieve g := by
  obtain ⟨T,hT⟩ := h
  refine ⟨T,fun t D p o z Tt pl split hD cD gD => ?_⟩
  obtain ⟨W,_,big,good⟩ := hT t D p o z Tt pl split hD cD gD
  cases W with
  | nil => have := Nat.one_le_two_pow (n := t/8); simp at big
  | cons w W => exact ⟨w, good w (List.mem_cons_self ..)⟩

/-- **A5, counting form (the paper claim, with 5gt for 3g(t+1)).** There is
g > 0 such that for arbitrarily long t a single b serves every prefix of
length t/8 with at least 2^(t/8)/(5gt) distinct starting values. -/
theorem census (M L r : Nat) (pm : 0<M) (cr : r.Coprime M)
    (sieve : ∀ g, 0<g → g.Coprime 6 → SieveCount g) :
    ∃ g, 0<g ∧ ∀ N0, ∃ t b : Nat, N0 ≤ t ∧ L<b ∧ b%M = r%M ∧ b%2=1 ∧ b%3≠0 ∧
      ∀ p : List Bool, p.length = t/8 → ∃ X : List Nat, X.Nodup ∧
        2^(t/8) ≤ 5*g*t*X.length ∧ ∀ x ∈ X, ∃ tail : List Bool, x.Coprime b ∧
          trace b x (p++tail) x ∧ (p++tail).length = t ∧ ∀ k, L*b < runB b x k := by
  have pick (g : Nat) : ∃ T, 0<g → g.Coprime 6 → ∀ t D (p : List Bool) (o z : Nat),
      T ≤ t → p.length = t/8 → p.length+2*(t/8)+o+z = t → D < 2^t → D.Coprime 6 → g ∣ D →
      ∃ W : List (List Bool), W.Nodup ∧ 2^(t/8) ≤ 5*g*t*W.length ∧
        ∀ w ∈ W, w.length = t/8 ∧ g ∣ Family.correction (word p w o z) ∧
          (Family.correction (word p w o z)/g).Coprime (D/g) := by
    by_cases h : 0<g ∧ g.Coprime 6
    · obtain ⟨T,hT⟩ := sieve g h.1 h.2
      exact ⟨T,fun _ _ => hT⟩
    · exact ⟨0,fun a b => absurd ⟨a,b⟩ h⟩
  obtain ⟨g,gpos,cg,fr⟩ := frame M L r pm cr (fun g => Classical.choose (pick g))
  refine ⟨g,gpos,fun N0 => ?_⟩
  obtain ⟨t,b,Tt,lt,lb,bM,ob,b3,all⟩ := fr N0
  refine ⟨t,b,lt,lb,bM,ob,b3,fun p pl => ?_⟩
  obtain ⟨o,z,D,split,hD,cD,gD,_,each⟩ := all p pl
  obtain ⟨W,nd,big,good⟩ := Classical.choose_spec (pick g) gpos cg t D p o z Tt pl split hD cD gD
  let X := W.map (fun w => Family.correction (word p w o z)/g)
  refine ⟨X,?_,by simpa [X] using big,?_⟩
  · unfold List.Nodup at nd ⊢
    rw [List.pairwise_map]
    refine nd.imp_of_mem (fun {w w'} hw hw' ne e => ne ?_)
    obtain ⟨wl,gC,cop⟩ := good w hw
    obtain ⟨wl',gC',cop'⟩ := good w' hw'
    obtain ⟨_,tr,len,_⟩ := each w wl gC cop
    obtain ⟨_,tr',len',_⟩ := each w' wl' gC' cop'
    rw [e] at tr
    exact word_inj (wl.trans wl'.symm) (trace_word _ _ (len.trans len'.symm) tr tr')
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.1 hx
    obtain ⟨wl,gC,cop⟩ := good w hw
    obtain ⟨cx,tr,len,high⟩ := each w wl gC cop
    have e : p ++ (pairs w ++ List.replicate o true ++ List.replicate z false) = word p w o z := by
      simp [word]
    exact ⟨pairs w ++ List.replicate o true ++ List.replicate z false,cx,e ▸ tr,e ▸ len,high⟩

end Collatz.Combined
