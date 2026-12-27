module
public import OrderLaws.Intervals
public import OrderLaws.Language

/-! # The tree property in the one-relation reduct -/
@[expose] public section
noncomputable section
namespace OrderLaws
open FirstOrder FirstOrder.Language SimplicityViaCuts

@[instance_reducible] def Diagram.graph (D : Diagram) : G.Structure ℕ :=
  graphStructure D.R

def Diagram.theory (D : Diagram) : G.Theory :=
  letI := D.graph
  G.completeTheory ℕ

theorem Diagram.complete (D : Diagram) : D.theory.IsComplete :=
  letI := D.graph
  completeTheory.isComplete _ _

def arrowFormula {α : Type} (x y : α) : G.Formula α :=
  Relations.formula (show G.Relations 2 from Symbol.arrow)
    (fun i => Term.var (if i.val = 0 then x else y))

def betweenFormula : G.Formula (Unit ⊕ Bool) :=
  arrowFormula (.inr false) (.inl ()) ⊓ arrowFormula (.inl ()) (.inr true)

def ends (s : List ℕ) (b : Bool) :=
  ratIndex (if b then (Interval.node s).hi else (Interval.node s).lo)

theorem Diagram.tree {D : Diagram} (rich : D.Rich)
    (chain : ∀ x y : ℚ, x < y → D.R (ratIndex x) (ratIndex y)) :
    TP D.theory := by
  let := D.graph
  have h (x : Unit → ℕ) (y : Bool → ℕ) :
      Holds betweenFormula x y ↔ D.R (y false) (x ()) ∧ D.R (x ()) (y true) := by
    unfold Holds betweenFormula arrowFormula
    rw [Formula.realize_inf,Formula.realize_rel,Formula.realize_rel]
    rfl
  let : ℕ ⊨ D.theory := model_completeTheory
  refine ⟨Theory.ModelType.of D.theory ℕ,Unit,Bool,inferInstance,inferInstance,
    betweenFormula,ends,2,le_rfl,?_,?_⟩
  · intro s
    obtain ⟨a,ha⟩ := Interval.inside s
    refine ⟨fun _ => ratIndex a,?_⟩
    intro t ht
    exact (h _ _).mpr ⟨chain _ _ (ha t ht).1,chain _ _ (ha t ht).2⟩
  · rintro s f hf ⟨x,hx⟩
    have gap : (Interval.node (s ++ [f 0])).hi < (Interval.node (s ++ [f 1])).lo := by
      rw [Interval.down,Interval.down]
      exact (Interval.node s).separated (hf (show 0 < 1 by decide))
    exact rich.noTriangle ((h _ _).mp (hx 0)).2 (chain _ _ gap) ((h _ _).mp (hx 1)).1

end OrderLaws
end
end
