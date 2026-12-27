module
public import GraphLevels.Blocks

/-! # First-order graph formulas for the paths and the finite levels -/
@[expose] public section
noncomputable section
namespace OrderLaws.GraphLevels
open FirstOrder FirstOrder.Language
variable {α : Type}

/-- Using iExs here quantifies exactly m vertices in the graph language. -/
def pathsFormula (m : ℕ) (x : α) (y : ℕ → α) : G.Formula α :=
  Formula.iExs (Fin m)
    ((Formula.iInf fun i : {p : Fin m × Fin m // p.1 ≠ p.2} =>
      (Term.equal (Term.var (Sum.inr i.val.1)) (Term.var (Sum.inr i.val.2))).not) ⊓
    Formula.iInf fun i : Fin m => arrowFormula (Sum.inl x) (Sum.inr i) ⊓
      Formula.iInf fun j : Fin m => arrowFormula (Sum.inr i) (Sum.inl (y j)))

variable {M : Type} [G.Structure M]

def link (a b : M) : Prop := Structure.RelMap (show G.Relations 2 from Symbol.arrow)
  (fun i => if i.val = 0 then a else b)

theorem arrow_eval (x y : α) (v : α → M) :
    (arrowFormula x y).Realize v ↔ link (v x) (v y) := by
  unfold arrowFormula link
  rw [Formula.realize_rel,iff_eq_eq]
  congr 1
  ext i
  simp only [Term.realize_var]
  split <;> rfl

theorem paths_eval (m : ℕ) (x : α) (y : ℕ → α) (v : α → M) :
    (pathsFormula m x y).Realize v ↔ Paths link m (v x) (v ∘ y) := by
  unfold pathsFormula Paths
  rw [Formula.realize_iExs]
  apply exists_congr
  intro w
  simp only [Formula.realize_inf,Formula.realize_iInf,Formula.realize_not,
    Formula.realize_equal,Term.realize_var,arrow_eval,Sum.elim_inl,Sum.elim_inr,
    Function.comp_apply]
  apply and_congr_left'
  constructor
  · intro neq a b hab
    by_contra ne
    exact neq ⟨(a,b),ne⟩ hab
  · exact fun inj i eq => i.property (inj eq)

theorem paths_truth (D : Diagram) (m : ℕ) (x : α) (y : ℕ → α) (v : α → ℕ) :
    letI := D.graph
    (pathsFormula m x y).Realize v ↔ Paths D.R m (v x) (v ∘ y) := by
  let := D.graph
  exact paths_eval _ _ _ _

/-- The i-th formula has one object variable and a countably indexed list
of parameters. It reads only the first width i entries. -/
def levelFormula (i : ℕ) : G.Formula (Unit ⊕ ℕ) :=
  pathsFormula (width i) (.inl ()) Sum.inr

theorem level_eval (i : ℕ) (x : Unit → M) (y : ℕ → M) :
    SimplicityViaCuts.Holds (levelFormula i) x y ↔ Paths link (width i) (x ()) y :=
  paths_eval (α := Unit ⊕ ℕ) (width i) (Sum.inl ()) Sum.inr (Sum.elim x y)

theorem level_truth (D : Diagram) (i : ℕ) (x : Unit → ℕ) (y : ℕ → ℕ) :
    D.holds (levelFormula i) x y ↔ Level D.R i (x ()) y :=
  paths_truth (α := Unit ⊕ ℕ) D (width i) (Sum.inl ()) Sum.inr (Sum.elim x y)

def index (k j : ℕ) : Fin (width k) :=
  if h : j < width k then ⟨j,h⟩ else ⟨0,width_pos _⟩

def take (k : ℕ) (y : ℕ → ℕ) (j : Fin (width k)) := y j

theorem level_take (R : ℕ → ℕ → Prop) {i k : ℕ} (h : i ≤ k) (x : ℕ) (y : ℕ → ℕ) :
    Level R i x (take k y ∘ index k) ↔ Level R i x y := by
  have he (j : Fin (width i)) : (take k y ∘ index k) j = y j := by
    simp only [take,index,Function.comp_apply,dite_eq_left (j.val_lt_of_le (width_mono.monotone h))]
  unfold Level Paths
  simp only [he]

/-- The finite formula excluding cycles of length k + 1. -/
def stepFormula (k : ℕ) : G.Formula (Fin (width k) ⊕ Fin (width k)) :=
  let A : ℕ → (Fin (width k) ⊕ Fin (width k)) ⊕ Unit := fun j => .inl (.inl (index k j))
  let B : ℕ → (Fin (width k) ⊕ Fin (width k)) ⊕ Unit := fun j => .inl (.inr (index k j))
  let P := fun i => pathsFormula (width i) (Sum.inr ()) A
  let Q := fun i => pathsFormula (width i) (Sum.inr ()) B
  (Formula.iInf fun i : Fin k => Formula.iAlls Unit ((P (i.val+1)).imp (Q i))) ⊓
    Formula.iExs Unit (Q k ⊓ (P 0).not)

def Step (R : ℕ → ℕ → Prop) (k : ℕ) (A B : ℕ → ℕ) :=
  (∀ i < k, ∀ x, Level R (i+1) x A → Level R i x B) ∧
    ∃ x, Level R k x B ∧ ¬Level R 0 x A

theorem step_truth (D : Diagram) (k : ℕ) (a b : Fin (width k) → ℕ) :
    D.holds (stepFormula k) a b ↔ Step D.R k (a ∘ index k) (b ∘ index k) := by
  let := D.graph
  change (stepFormula k).Realize (Sum.elim a b) ↔ _
  unfold stepFormula
  simp only [Formula.realize_inf,Formula.realize_iInf,Formula.realize_iAlls,Formula.realize_imp,
    Formula.realize_iExs,Formula.realize_not,paths_truth D,Sum.elim_inr]
  constructor
  · rintro ⟨g,x,hx,hn⟩
    exact ⟨fun i hi t ht => g ⟨i,hi⟩ (fun _ => t) ht, x (),hx,hn⟩
  · rintro ⟨g,x,hx,hn⟩
    exact ⟨fun i t ht => g _ i.isLt (t ()) ht, (fun _ => x),hx,hn⟩

end OrderLaws.GraphLevels
end
end
