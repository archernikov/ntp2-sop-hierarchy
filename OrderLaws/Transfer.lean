module
public import OrderLaws.Truth

/-!
# Transfer of finite configurations

Over a finite list of parameters, record all truth vectors of a fixed
formula as its object tuple varies. The existence of a list with a given
collection of truth vectors is expressed by a single sentence.
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open FirstOrder FirstOrder.Language SimplicityViaCuts
open scoped Classical
variable {L : Language.{0,0}} {α β I M X Y : Type}

def Patterns (R : X → Y → Prop) (y : I → Y) (s : I → Prop) :=
  ∃ x, ∀ i, R x (y i) ↔ s i

namespace Transfer
variable [L.Structure M]

def literal (p : Prop) (φ : L.Formula I) : L.Formula I :=
  if p then φ else φ.not

theorem literal_iff (p : Prop) (φ : L.Formula I) (x : I → M) :
    (literal p φ).Realize x ↔ (φ.Realize x ↔ p) := by
  by_cases h : p <;> simp [literal,h]

def entry (φ : L.Formula (α ⊕ β)) (i : I) : L.Formula ((I × β) ⊕ α) :=
  φ.relabel (Sum.elim Sum.inr (fun b => Sum.inl (i,b)))

theorem entry_iff (φ : L.Formula (α ⊕ β)) (i : I) (w : I × β → M) (x : α → M) :
    (entry φ i).Realize (Sum.elim w x) ↔ Holds φ x (fun b => w (i,b)) := by
  rw [entry,Formula.realize_relabel,Holds]
  have e : Sum.elim w x ∘ Sum.elim Sum.inr (fun b => Sum.inl (i,b)) =
      Sum.elim x (fun b => w (i,b)) := by ext a; cases a <;> rfl
  rw [e]

variable [Finite I] [Finite α]

def vector (φ : L.Formula (α ⊕ β)) (s : I → Prop) : L.Formula (I × β) :=
  (Formula.iInf (fun i => literal (s i) (entry φ i))).iExs α

theorem vector_iff (φ : L.Formula (α ⊕ β)) (s : I → Prop) (w : I × β → M) :
    (vector φ s).Realize w ↔ Patterns (Holds φ) (fun i b => w (i,b)) s := by
  simp only [vector,Formula.realize_iExs,Formula.realize_iInf,literal_iff,entry_iff,Patterns]

variable [Finite β]

def table (φ : L.Formula (α ⊕ β)) (q : (I → Prop) → Prop) : L.Sentence :=
  ((Formula.iInf (fun s => literal (q s) (vector φ s))).relabel
    (Sum.inr : I × β → Empty ⊕ I × β)).iExs (I × β)

theorem table_iff (φ : L.Formula (α ⊕ β)) (q : (I → Prop) → Prop) :
    M ⊨ table φ q ↔ ∃ w : I × β → M, ∀ s, Patterns (Holds φ) (fun i b => w (i,b)) s ↔ q s := by
  simp only [table,Sentence.Realize,Formula.realize_iExs,Formula.realize_relabel,
    Formula.realize_iInf,literal_iff,vector_iff]
  rfl

end Transfer

theorem transfer (D : Diagram) (M : D.theory.ModelType.{0,0,0})
    [Finite I] [Finite α] [Finite β] (φ : G.Formula (α ⊕ β)) (y : I → β → M) :
    ∃ v : I → β → ℕ, ∀ s, Patterns (D.holds φ) v s ↔ Patterns (Holds φ) y s := by
  let := D.graph
  let q := Patterns (Holds φ) y
  have ht : M ⊨ Transfer.table φ q :=
    (Transfer.table_iff _ _).mpr ⟨fun p => y p.1 p.2,fun _ => Iff.rfl⟩
  have hm : M ⊨ G.completeTheory ℕ := show M ⊨ D.theory from inferInstance
  have h := (realize_iff_of_model_completeTheory ℕ M (Transfer.table φ q)).mp ht
  obtain ⟨w,hw⟩ := (Transfer.table_iff _ _).mp h
  exact ⟨fun i b => w (i,b),hw⟩

theorem same_patterns {X' Y' : Type} {R : X → Y → Prop} {R' : X' → Y' → Prop}
    {y : I → Y} {v : I → Y'} (h : ∀ s, Patterns R y s ↔ Patterns R' v s) (x : X) :
    ∃ x', ∀ i, R' x' (v i) ↔ R x (y i) :=
  (h (fun i => R x (y i))).mp ⟨x,fun _ => Iff.rfl⟩

end OrderLaws
end
end
