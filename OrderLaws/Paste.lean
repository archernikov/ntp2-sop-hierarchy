module

public import OrderLaws.Coupling
public import OrderLaws.Locality

/-! # Amalgamation over finite order restrictions -/
@[expose] public section
noncomputable section
namespace OrderLaws
variable {V Ω : Type}

namespace View
variable (F : View V Ω)

/-- Gluing two laws using a finite code for overlap. -/
theorem glue (p : F.Pastes) (A B : Set V) {K : Type} [Fintype K] (q : Ω → K)
    (hq : ∀ x y, F.same (A ∩ B) x y ↔ q x = q y)
    {μ ν : Law Ω} (h : F.SameLaw (A ∩ B) μ ν) :
    ∃ η, F.SameLaw A μ η ∧ F.SameLaw B ν η := by
  classical
  have hm : μ.mass q = ν.mass q := by
    ext k
    let f (x : Ω) : ℝ := if q x = k then 1 else 0
    have hf : F.Local (A ∩ B) f := by
      intro x y he
      unfold f
      rw [(hq x y).mp he]
    exact (h f hf).symm
  have sel (x y : Ω) : ∃ z, q x = q y → F.same A z x ∧ F.same B z y := by
    by_cases he : q x = q y
    · obtain ⟨z,hz⟩ := p A B x y ((hq x y).mpr he)
      exact ⟨z,fun _ => hz⟩
    · exact ⟨x, fun e => (he e).elim⟩
  choose g hg using sel
  refine ⟨μ.coupling q ν g hm, ?_, ?_⟩
  · intro f hf
    exact μ.joined_left q ν g hm f (fun x y hxy => hf (hg x y hxy).1)
  · intro f hf
    exact μ.joined_right q ν g hm f (fun x y hxy => hf (hg x y hxy).2)

end View

namespace Arrangement

def code (A : Set V) (x : Arrangement V) : ↥A → ↥A → Prop :=
  fun i j => x.lt i.val j.val

theorem code_eq (A : Set V) (x y : Arrangement V) :
    (view V).same A x y ↔ code A x = code A y := by
  constructor
  · intro h
    exact funext fun i => funext fun j => propext (h _ i.2 _ j.2)
  · intro h i hi j hj
    exact Iff.of_eq (congrFun (congrFun h ⟨i,hi⟩) ⟨j,hj⟩)

theorem finite_sampling {A : Set V} (hA : A.Finite) {f : Arrangement V → ℝ}
    (hf : (view V).Local A f) : SmallRange f := by
  classical
  let := hA.fintype
  have e (v : ↥(Set.range (code A))) := v.property
  let g : ↥(Set.range (code A)) → ℝ := fun v => f (Classical.choose (e v))
  apply (Set.finite_range g).subset
  rintro _ ⟨x,rfl⟩
  let v : ↥(Set.range (code A)) := ⟨code A x,x,rfl⟩
  exact ⟨v, hf ((code_eq A _ _).mpr (Classical.choose_spec (e v)))⟩

/-- Merging laws over a finite overlap, including the case of arbitrary
finite marginals on the two sides. -/
theorem jointLaw (A B : Set V) (hf : (A ∩ B).Finite)
    {μ ν : Law (Arrangement V)} (h : (view V).SameLaw (A ∩ B) μ ν) :
    ∃ η, (view V).SameLaw A μ η ∧ (view V).SameLaw B ν η := by
  classical
  let := hf.fintype
  exact (view V).glue (pastes V) A B (code (A ∩ B)) (code_eq _) h

end Arrangement
end OrderLaws
end
end
