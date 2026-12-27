module
public import OrderLaws.Nearby

/-! # Evaluating first-order graph formulas in aligned coordinates -/
@[expose] public section
noncomputable section
namespace OrderLaws
open FirstOrder FirstOrder.Language

variable {α β : Type} {n k : ℕ}

theorem variable_term (t : G.Term α) : ∃ x, t = Term.var x := by
  cases t with
  | var x => exact ⟨x,rfl⟩
  | func r _ => exact (show Empty from r).elim

namespace Diagram

def sat (D : Diagram) (φ : G.BoundedFormula α n) (u : α → ℕ) (v : Fin n → ℕ) :=
  @BoundedFormula.Realize G ℕ D.graph α n φ u v

def truth (D : Diagram) (φ : G.Formula α) (u : α → ℕ) :=
  @Formula.Realize G ℕ D.graph α φ u

def holds (D : Diagram) (φ : G.Formula (α ⊕ β)) (x : α → ℕ) (y : β → ℕ) :=
  D.truth φ (Sum.elim x y)

theorem sat_equal (D : Diagram) (u : α → ℕ) (v : Fin n → ℕ) (x y : α ⊕ Fin n) :
    D.sat (.equal (.var x) (.var y)) u v ↔ Sum.elim u v x = Sum.elim u v y := Iff.rfl

theorem sat_rel (D : Diagram) (u : α → ℕ) (v : Fin n → ℕ)
    (ts : Fin 2 → G.Term (α ⊕ Fin n)) {x y : α ⊕ Fin n}
    (hx : ts 0 = Term.var x) (hy : ts 1 = Term.var y) :
    D.sat (.rel Symbol.arrow ts) u v ↔ D.R (Sum.elim u v x) (Sum.elim u v y) := by
  let := D.graph
  change D.R ((ts 0).realize (Sum.elim u v)) ((ts 1).realize (Sum.elim u v)) ↔ _
  rw [hx,hy]
  rfl

theorem sat_imp (D : Diagram) (u : α → ℕ) (v : Fin n → ℕ)
    (φ ψ : G.BoundedFormula α n) :
    D.sat (.imp φ ψ) u v ↔ (D.sat φ u v → D.sat ψ u v) := Iff.rfl

theorem sat_all (D : Diagram) (u : α → ℕ) (v : Fin n → ℕ)
    (φ : G.BoundedFormula α (n+1)) :
    D.sat (.all φ) u v ↔ ∀ a, D.sat φ u (Fin.snoc v a) := Iff.rfl

@[simp] theorem pull_R (D : Diagram) (p : Perm) (x y : ℕ) :
    (D.pull p).R x y ↔ D.R (p x) (p y) := by
  have eq : (Atom.atPair x y).go p = Atom.atPair (p x) (p y) := by
    unfold Atom.go Atom.atPair
    congr 1
    ext
    simp [apply_ite p]
  change D.yes ((Atom.atPair x y).go p) ↔ _
  rw [eq]
  rfl

theorem sat_pull (D : Diagram) (p : Perm) (φ : G.BoundedFormula α n)
    (u : α → ℕ) (v : Fin n → ℕ) :
    (D.pull p).sat φ u v ↔ D.sat φ (p ∘ u) (p ∘ v) := by
  induction φ with
  | falsum => rfl
  | equal t s =>
    obtain ⟨x,rfl⟩ := variable_term t
    obtain ⟨y,rfl⟩ := variable_term s
    rw [sat_equal,sat_equal,← Sum.comp_elim]
    exact p.apply_eq_iff_eq.symm
  | rel r ts =>
    change Symbol _ at r
    cases r
    obtain ⟨x,hx⟩ := variable_term (ts 0)
    obtain ⟨y,hy⟩ := variable_term (ts 1)
    rw [sat_rel _ _ _ _ hx hy,sat_rel _ _ _ _ hx hy,pull_R,← Sum.comp_elim]
    rfl
  | imp φ ψ hf hg => rw [sat_imp,sat_imp,hf,hg]
  | all φ ih =>
    rw [sat_all,sat_all]
    constructor
    · intro h a
      obtain ⟨b,rfl⟩ := p.surjective a
      rw [← Fin.comp_snoc]
      exact (ih _).mp (h b)
    · intro h a
      apply (ih _).mpr
      rw [Fin.comp_snoc]
      exact h _

theorem truth_pull (D : Diagram) (p : Perm) (φ : G.Formula α) (u : α → ℕ) :
    (D.pull p).truth φ u ↔ D.truth φ (p ∘ u) := by
  have h := D.sat_pull p φ u default
  rw [Unique.eq_default (p ∘ (default : Fin 0 → ℕ))] at h
  unfold sat at h
  unfold truth Formula.Realize
  convert h using 2

theorem holds_pull (D : Diagram) (p : Perm) (φ : G.Formula (α ⊕ β))
    (x : α → ℕ) (y : β → ℕ) :
    (D.pull p).holds φ x y ↔ D.holds φ (p ∘ x) (p ∘ y) := by
  unfold holds
  rw [truth_pull,Sum.comp_elim]

end Diagram
end OrderLaws
end
end
