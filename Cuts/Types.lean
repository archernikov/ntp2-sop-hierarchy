module
public import Cuts.Uniform

/-!
Type equality in the reduct. Moving one parameter over a countable tuple
uses only finite conjunction, existential projection and saturation.
-/
open Filter
namespace SimplicityViaCuts
@[expose] public section
variable {X ι κ δ : Type} {R : X → X → Prop} {A B : Set X}

def Same (R : X → X → Prop) (A : Set X) (a b : ι → X) :=
  ∀ P, Over R A P → (P a ↔ P b)

variable {a b c : ι → X}

@[refl] theorem Same.refl (a : ι → X) : Same R A a a := fun _ _ => Iff.rfl

@[symm] theorem Same.symm (h : Same R A a b) : Same R A b a :=
  fun _ hp => (h _ hp).symm

theorem Same.trans (h : Same R A a b) (g : Same R A b c) : Same R A a c :=
  fun _ hp => (h _ hp).trans (g _ hp)

theorem Same.mono (h : Same R A a b) (hs : B ⊆ A) : Same R B a b :=
  fun _ hp => h _ (hp.mono hs)

theorem Same.comp (h : Same R A a b) (f : κ → ι) : Same R A (a ∘ f) (b ∘ f) :=
  fun _ hp => h _ (hp.comp f)

theorem Same.finite (h : ∀ (κ : Type) [Finite κ] (f : κ → ι),
    Same R A (a ∘ f) (b ∘ f)) : Same R A a b := by
  classical
  intro P hp
  obtain ⟨s,hs⟩ := hp.support
  rcases isEmpty_or_nonempty s with he|hne
  · exact hs _ _ fun i hi => (he.false ⟨i,hi⟩).elim
  let f (i : ι) : s := if h : i ∈ s then ⟨i,h⟩ else Classical.choice hne
  have hg (v : ι → X) : P v ↔ P ((v ∘ (Subtype.val : s → ι)) ∘ f) :=
    hs _ _ fun i hi => by simp [f,hi]
  exact (hg a).trans ((h s Subtype.val _ (hp.comp f)).trans (hg b).symm)

def attach (x : X) (a : ι → X) : Unit ⊕ ι → X := Sum.elim (fun _ => x) a

theorem Same.ex (h : Same R A a b) {P : (Unit ⊕ ι → X) → Prop}
    (hp : Over R A P) : (∃ x, P (attach x a)) ↔ ∃ x, P (attach x b) := by
  apply h
  apply Over.ex
  refine (hp.comp (Sum.elim (fun _ => Sum.inr ()) Sum.inl)).congr fun v => ?_
  exact iff_of_eq (congrArg P (funext fun i => by cases i <;> rfl))

theorem Test.exists {P : X → (ι → X) → Prop} (h : Test R A P) :
    Over R A (fun v => ∃ x, P x v) := by
  apply Over.ex
  exact Over.comp h (Sum.elim (fun _ => Sum.inr ()) Sum.inl)

theorem Test.specialize {P : X → (ι → X) → Prop} (h : Test R A P)
    (a : ι → X) (hs : A ⊆ B) (ha : ∀ i, a i ∈ B) :
    Over R B (fun v : Unit → X => P (v ()) a) := by
  refine Over.subst h hs (fun v => attach (v ()) a) ?_
  rintro (⟨⟩|i)
  · exact Coord.var _ _
  · exact Coord.param (ha i)

theorem Test.comp {P : X → (ι → X) → Prop} (h : Test R A P) (f : ι → κ) :
    Test R A (fun x v => P x (v ∘ f)) :=
  Over.comp h (Sum.map id f)

theorem Test.fix {P : X → (ι → X) → Prop} (h : Test R A P) (x : X)
    (hs : A ⊆ B) (hx : x ∈ B) : Over R B (P x) := by
  refine Over.subst h hs (fun v => attach x v) ?_
  rintro (⟨⟩|i)
  · exact Coord.param hx
  · exact Coord.var _ _

theorem Full.move [Countable ι] [Countable A] (hs : Full R)
    (he : Same R A a b) (x : X) :
    ∃ y, Same R A (attach x a) (attach y b) := by
  classical
  let D := {P : (Unit ⊕ ι → X) → Prop | Over R A P ∧ P (attach x a)}
  have dc : Countable D :=
    (over_countable R A (Unit ⊕ ι)).mono (fun _ h => h.1)
  let Q := fun (d : D) (v : Unit → X) => d.val (attach (v ()) b)
  have hd (d : D) : Over R (Set.univ : Set X) (Q d) := by
    refine d.property.1.subst (Set.subset_univ _) (fun v => attach (v ()) b) ?_
    rintro (⟨⟩|i)
    · exact Coord.var _ _
    · exact Coord.param (Set.mem_univ _)
  obtain ⟨v,hv⟩ := hs Q hd (by
    intro s
    have ho : Over R A (fun u => ∀ d : s, d.val.val u) :=
      Over.all fun d => d.val.property.1
    obtain ⟨y,hy⟩ := (he.ex ho).mp ⟨x,fun d => d.val.property.2⟩
    exact ⟨fun _ => y,fun d h => hy ⟨d,h⟩⟩)
  refine ⟨v (),fun P h => ⟨fun hp => hv ⟨P,h,hp⟩,?_⟩⟩
  intro hp
  by_contra hn
  exact hv ⟨_,h.not,hn⟩ hp

/-- A countable collection of unary conditions. -/
theorem Full.one [Countable δ] (h : Full R) (P : δ → X → Prop)
    (hP : ∀ d, Over R A (fun v : Unit → X => P d (v ())))
    (hf : ∀ s : Finset δ, ∃ x, ∀ d ∈ s, P d x) :
    ∃ x, ∀ d, P d x := by
  obtain ⟨v,hv⟩ := h (fun d (v : Unit → X) => P d (v ())) hP (by
    intro s
    obtain ⟨x,hx⟩ := hf s
    exact ⟨fun _ => x,hx⟩)
  exact ⟨v (),hv⟩

theorem same_limit {Z : Type} (U : Ultrafilter Z) (f : Z → ι → X)
    (h : ∀ P, Over R A P → (P a ↔ ∀ᶠ z in U, P (f z)))
    (g : ∀ P, Over R A P → ∀ᶠ z in U, P (f z) ↔ P b) : Same R A a b :=
  fun _ hp => (h _ hp).trans ((eventually_congr (g _ hp)).trans eventually_const)

end
end SimplicityViaCuts
