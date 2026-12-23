module
public import Cuts.Ramsey

/-!
Reduction on the object variables. We retain finite chains of every
length with gaps of arbitrary prescribed depth. The first level of
one fixed family must witness all strict differences. The argument
uses Ramsey for triples and requires no bound on the language.
-/

namespace SimplicityViaCuts
@[expose] public section
variable {X Y U V I : Type}

def Decreases (P : ℕ → X → Y → Prop) :=
  ∀ i x y, P (i+1) x y → P i x y

def Diagram [LT I] (P : ℕ → X → Y → Prop) (m : ℕ) (c : I → Y) :=
  ∀ i j, i < j →
    (∀ k x, P (k+1) x (c i) → P k x (c j)) ∧ (∃ x, P m x (c j) ∧ ¬ P 0 x (c i))

def Long (P : ℕ → X → Y → Prop) :=
  ∀ n m : ℕ, ∃ c : Fin n → Y, Diagram P m c

theorem Decreases.lower {P : ℕ → X → Y → Prop} (h : Decreases P)
    {i j : ℕ} (e : i ≤ j) (x : X) (y : Y) : P j x y → P i x y := by
  induction e with
  | refl => exact id
  | step _ ih => exact fun g => ih (h _ _ _ g)

namespace Fibres
variable (join : U → V → X) (P : ℕ → X → Y → Prop)

/-- Specialize the first tuple and retain the second. -/
def fibre (i : ℕ) (v : V) (a : U × Y) := P (i+1) (join a.1 v) a.2

/-- Project onto the first tuple, excluding a fixed earlier instance. -/
def project (k i : ℕ) (u : U) (a : Y × Y) :=
  ∃ v, P (k+1+i) (join u v) a.2 ∧ ¬ P 1 (join u v) a.1

variable {P join}

theorem fibre_down (h : Decreases P) : Decreases (fibre join P) :=
  fun _ _ _ => h _ _ _

theorem project_down (h : Decreases P) (k : ℕ) : Decreases (project join P k) := by
  rintro i u a ⟨v,hv,he⟩
  exact ⟨v,h _ _ _ hv,he⟩

/-- A witness to the previous gap at each noninitial position. -/
theorem previous [Nonempty U] [Nonempty V] {n m : ℕ} {c : Fin n → Y}
    (h : Diagram P m c) (sur : ∀ x, ∃ u v, join u v = x) :
    ∃ (u : Fin n → U) (v : Fin n → V), ∀ i j t, i < j → j < t →
      P m (join (u t) (v t)) (c t) ∧ ¬ P 1 (join (u t) (v t)) (c i) := by
  have hs (t : Fin n) : ∃ u v, ∀ i j, i < j → j < t →
      P m (join u v) (c t) ∧ ¬ P 1 (join u v) (c i) := by
    by_cases ht : 0 < t.val
    · let s : Fin n := ⟨t.val-1,by omega⟩
      have hst : s < t := by simp only [Fin.lt_def,s]; omega
      obtain ⟨x,hx,hx'⟩ := (h s t hst).2
      obtain ⟨u,v,rfl⟩ := sur x
      refine ⟨u,v,fun i j hij hjt => ⟨hx,?_⟩⟩
      have his : i < s := by simp only [Fin.lt_def,s]; omega
      exact fun he => hx' ((h _ _ his).1 0 _ he)
    · exact ⟨Classical.arbitrary U,Classical.arbitrary V,fun i j _ e => by omega⟩
  choose u v huv using hs
  exact ⟨u,v,fun i j t => huv t i j⟩

/-- The triple (i,j,t) records whether the fibre at the t-th
witness has a new point at j which fails level one at i. In the
positive case use the last t and vary i,j. In the negative case fix
the first i and vary j,t. -/
theorem split [Nonempty U] [Nonempty V] (sur : ∀ x, ∃ u v, join u v = x)
    (hl : Long P) : Long (fibre join P) ∨ ∃ k, Long (project join P k) := by
  apply or_iff_not_imp_left.mpr
  intro no
  unfold Long at no
  push Not at no
  obtain ⟨b,k,hb⟩ := no
  refine ⟨k,?_⟩
  intro n m
  choose a ha using fun l => hl l (k+1+m)
  choose u v hv using fun l => previous (ha l) sur
  let C := fun l (i j t : Fin l) =>
    ∃ w, P (k+1) (join (u l t) w) (a l j) ∧ ¬ P 1 (join (u l t) w) (a l i)
  let N := b+n+2
  obtain ⟨l,f,c,hf,hc⟩ := EM.ramsey_three C N
  have hn : ¬ c := by
    intro hc'
    let t : Fin N := ⟨b,by unfold N; omega⟩
    let g := fun i : Fin b => (⟨i.val,by unfold N; omega⟩ : Fin N)
    apply hb (fun i => (u l (f t),a l (f (g i))))
    intro i j hij
    have h : g i < g j := hij
    have h' : g j < t := j.isLt
    obtain ⟨w,hw,he⟩ := (hc _ _ _ h h').mpr hc'
    exact ⟨fun r z => (ha l _ _ (hf h)).1 (r+1) _,w,hw,he⟩
  let o : Fin N := ⟨0,by unfold N; omega⟩
  let g := fun i : Fin n => (⟨i.val+1,by unfold N; omega⟩ : Fin N)
  refine ⟨fun i => (a l (f o),a l (f (g i))),?_⟩
  intro i j hij
  have h : g i < g j := Nat.succ_lt_succ hij
  have h' : o < g i := Nat.succ_pos _
  obtain ⟨hp,he⟩ := hv l _ _ _ (hf h') (hf h)
  refine ⟨?_,u l (f (g j)),⟨v l (f (g j)),hp,he⟩,?_⟩
  · rintro r z ⟨w,hw,he⟩
    exact ⟨w,(ha l _ _ (hf h)).1 (k+1+r) _ hw,he⟩
  · exact fun hx => hn ((hc _ _ _ h' h).mp hx)

end Fibres
end
end SimplicityViaCuts
