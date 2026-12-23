module
public import Cuts.Parameters
public import Cuts.Walk

/-!
Countable saturation in the reduct. The index of a type is allowed to
be any countable type. The last lemma is the step from finite diagrams
to a sequence with all the prescribed marginal distributions on formulas.
-/
open FirstOrder FirstOrder.Language Filter
namespace SimplicityViaCuts
@[expose] public section

variable {X ι δ Z : Type} {R : X → X → Prop} {A : Set X}

theorem Over.support {P : (ι → X) → Prop} (h : Over R A P) :
    ∃ s : Finset ι, ∀ v w : ι → X, (∀ i ∈ s, v i = w i) → (P v ↔ P w) := by
  classical
  obtain ⟨Q,hQ,hq⟩ := h
  obtain ⟨s,hs⟩ := hQ.support
  let f : ι ⊕ A → Finset ι := Sum.elim (fun i => {i}) (fun _ => ∅)
  refine ⟨s.biUnion f,fun v w he =>
    (hq v).symm.trans ((hs (readAt A v) (readAt A w) ?_).trans (hq w))⟩
  rintro (i|_) hi
  · exact he i (Finset.mem_biUnion.mpr ⟨Sum.inl i,hi,Finset.mem_singleton_self _⟩)
  · rfl

theorem Over.finite {P : (ι → X) → Prop} (h : Over R A P) :
    ∃ B : Set X, B.Finite ∧ B ⊆ A ∧ Over R B P := by
  classical
  rcases A.eq_empty_or_nonempty with ha|⟨a,ha⟩
  · exact ⟨A,ha.symm ▸ Set.finite_empty,Set.Subset.rfl,h⟩
  obtain ⟨Q,hQ,hq⟩ := h
  obtain ⟨s,hs⟩ := hQ.support
  let f : ι ⊕ A → X := Sum.elim (fun _ => a) Subtype.val
  let B := insert a (f '' (s : Set (ι ⊕ A)))
  have sub : B ⊆ A := by
    rintro _ (rfl|⟨i,_,rfl⟩)
    · exact ha
    · cases i with
      | inl _ => exact ha
      | inr b => exact b.property
  let g (u : A) : B :=
    if h : u.val ∈ B then ⟨u.val,h⟩ else ⟨a,Set.mem_insert _ _⟩
  refine ⟨B,(s.finite_toSet.image _).insert _,sub,_,hQ.comp (Sum.map id g),
    fun v => (hs _ _ ?_).trans (hq v)⟩
  rintro (i|b) hi
  · rfl
  · have hb : b.val ∈ B := .inr ⟨.inr b,hi,rfl⟩
    exact show (g b).val = b.val from by simp [g,hb]

/-- Countable families of formulas with arbitrary parameters. -/
def Full (R : X → X → Prop) : Prop :=
  ∀ {δ ι : Type} [Countable δ] {A : Set X} (P : δ → (ι → X) → Prop),
    (∀ d, Over R A (P d)) →
    (∀ s : Finset δ, ∃ v, ∀ d ∈ s, P d v) → ∃ v, ∀ d, P d v

theorem CountSat.full {L : Language.{0,0}} {M α : Type} [L.Structure M] [Finite α]
    (cs : CountSat L M) {E : (α → M) → (α → M) → Prop} (hE : Fam L E) :
    Full E := by
  intro δ ι _ A P hP h
  let Q := fun d (v : ι × α → M) => P d (fun i j => v (i,j))
  have hd (d : δ) : WithParams L (Q d) := by
    obtain ⟨S,hS,hs⟩ := hP d
    let u := fun p : (ι ⊕ A) × α =>
      Sum.elim (fun i => Sum.inr (i,p.2)) (fun b : A => Sum.inl (b.val p.2)) p.1
    obtain ⟨φ,hφ⟩ := (hS.translate hE).params u
    refine ⟨φ,fun v => (hφ v).trans ?_⟩
    have eq : (fun i j => (Sum.elim id v ∘ u) (i,j)) =
        readAt A (fun i j => v (i,j)) := by
      funext i j
      cases i <;> rfl
    exact (iff_of_eq (congrArg S eq)).trans (hs _)
  obtain ⟨v,hv⟩ := cs Q hd (by
    intro s
    obtain ⟨v,hv⟩ := h s
    exact ⟨Function.uncurry v,hv⟩)
  exact ⟨fun i j => v (i,j),hv⟩

/-- Realize the complete type selected by an ultrafilter. -/
theorem Full.sample [Countable ι] (h : Full R) (A : Set X) [Countable A]
    (u : Ultrafilter Z) (f : Z → ι → X) :
    ∃ v : ι → X, ∀ P, Over R A P → (P v ↔ ∀ᶠ z in u, P (f z)) := by
  classical
  let D := {P : (ι → X) → Prop | Over R A P}
  have dc : Countable D := over_countable R A ι
  let Q := fun (d : D) v => d.val v ↔ ∀ᶠ z in u, d.val (f z)
  have hd (d : D) : Over R A (Q d) :=
    Over.iff d.property (Over.const _ _ _)
  have hq (d : D) : ∀ᶠ z in u, Q d (f z) := by
    by_cases he : ∀ᶠ z in u, d.val (f z)
    · exact he.mono fun _ hz => iff_of_true hz he
    · exact (Ultrafilter.eventually_not.mpr he).mono fun _ hz => iff_of_false hz he
  obtain ⟨v,hv⟩ := h Q hd (by
    intro s
    obtain ⟨z,hz⟩ := (eventually_all.mpr (fun i : s => hq i.val)).exists
    exact ⟨f z,fun d h' => hz ⟨d,h'⟩⟩)
  exact ⟨v,fun P hP => hv ⟨P,hP⟩⟩

theorem Full.limit [Countable ι] (h : Full R) (A : Set X) [Countable A]
    (f : ℕ → ι → X) :
    ∃ v : ι → X, ∀ P, Over R A P → (∀ᶠ n in atTop, P (f n)) → P v := by
  obtain ⟨v,hv⟩ := h.sample A (hyperfilter ℕ) f
  exact ⟨v,fun P hP hp => (hv P hP).mpr (hp.filter_mono Nat.hyperfilter_le_atTop)⟩

end
end SimplicityViaCuts
