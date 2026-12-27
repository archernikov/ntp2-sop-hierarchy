module
public import OrderLaws.Expansion

/-! # Evaluation in the expansion and invariance under permutations -/
@[expose] public section
noncomputable section
namespace OrderLaws.Diagram
open FirstOrder FirstOrder.Language SimplicityViaCuts

variable {α β : Type} {n : ℕ}

def holds (D : Diagram) (φ : G.Formula (α ⊕ β)) (x : α → ℕ) (y : β → ℕ) :=
  @Formula.Realize G ℕ D.graph _ φ (Sum.elim x y)

def value (D : Diagram) (u : α → ℕ) (t : LStar.Term α) :=
  @Term.realize LStar ℕ D.expansion α u t

def sat (D : Diagram) (φ : LStar.BoundedFormula α n) (u : α → ℕ) (v : Fin n → ℕ) :=
  @BoundedFormula.Realize LStar ℕ D.expansion α n φ u v

def truth (D : Diagram) (φ : LStar.Formula α) (u : α → ℕ) :=
  @Formula.Realize LStar ℕ D.expansion α φ u

def instanceOf (D : Diagram) (φ : LStar.Formula (α ⊕ β)) (x : α → ℕ) (y : β → ℕ) :=
  D.truth φ (Sum.elim x y)

theorem sat_equal (D : Diagram) (u : α → ℕ) (v : Fin n → ℕ) (t s : LStar.Term (α ⊕ Fin n)) :
    D.sat (.equal t s) u v ↔ D.value (Sum.elim u v) t = D.value (Sum.elim u v) s := Iff.rfl

theorem sat_rel (D : Diagram) (u : α → ℕ) (v : Fin n → ℕ)
    (t : Tag) (h : t.valid) (ts : Fin t.ar → LStar.Term (α ⊕ Fin n)) :
    D.sat (.rel (Predicate.tag t h) ts) u v ↔
      D.yes ⟨t,fun j => D.value (Sum.elim u v) (ts j)⟩ := Iff.rfl

theorem sat_imp (D : Diagram) (u : α → ℕ) (v : Fin n → ℕ)
    (φ ψ : LStar.BoundedFormula α n) :
    D.sat (.imp φ ψ) u v ↔ (D.sat φ u v → D.sat ψ u v) := Iff.rfl

theorem sat_all (D : Diagram) (u : α → ℕ) (v : Fin n → ℕ)
    (φ : LStar.BoundedFormula α (n+1)) :
    D.sat (.all φ) u v ↔ ∀ a, D.sat φ u (Fin.snoc v a) := Iff.rfl

def rename (D : Diagram) (p : Perm) :
    @Language.Equiv LStar ℕ ℕ (D.pull p).expansion D.expansion := by
  refine @Language.Equiv.mk LStar ℕ ℕ (D.pull p).expansion D.expansion p ?_ ?_
  · intro n f
    change Unary n at f
    cases f with
    | op a => exact fun x => D.pull_f p a.1 a.2 (x 0)
  · intro n r
    change Predicate n at r
    cases r
    intro _
    exact Iff.rfl

theorem sat_pull (D : Diagram) (p : Perm) (φ : LStar.BoundedFormula α n)
    (u : α → ℕ) (v : Fin n → ℕ) :
    (D.pull p).sat φ u v ↔ D.sat φ (p ∘ u) (p ∘ v) := by
  exact (@StrongHomClass.realize_boundedFormula LStar ℕ ℕ (D.pull p).expansion
    D.expansion α n _ _ _ (D.rename p) φ u v).symm

theorem truth_pull (D : Diagram) (p : Perm) (φ : LStar.Formula α) (u : α → ℕ) :
    (D.pull p).truth φ u ↔ D.truth φ (p ∘ u) := by
  exact (@StrongHomClass.realize_formula LStar ℕ ℕ (D.pull p).expansion
    D.expansion α _ _ _ (D.rename p) φ u).symm

theorem holds_pull (D : Diagram) (p : Perm) (φ : LStar.Formula (α ⊕ β))
    (x : α → ℕ) (y : β → ℕ) :
    (D.pull p).instanceOf φ x y ↔ D.instanceOf φ (p ∘ x) (p ∘ y) := by
  unfold instanceOf
  rw [truth_pull,Sum.comp_elim]

/-- The finite-configuration arguments will apply to both languages. -/
def Interprets (D : Diagram) (L : Language.{0,0}) [L.Structure ℕ] :=
  ∀ {α β : Type} (φ : L.Formula (α ⊕ β)),
    ∃ ψ : LStar.Formula (α ⊕ β), D.instanceOf ψ = Holds (M := ℕ) φ

theorem interprets_graph (D : Diagram) : letI := D.graph
    D.Interprets G := by
  let := D.graph
  let := D.expansion
  have := D.expansionOn
  intro α β φ
  exact ⟨includeGraph.onFormula φ,funext fun x => funext fun y =>
    propext (includeGraph.realize_onFormula φ (v := Sum.elim x y))⟩

theorem interprets_star (D : Diagram) : letI := D.expansion
    D.Interprets LStar :=
  fun φ => ⟨φ,rfl⟩

end OrderLaws.Diagram
end
end
