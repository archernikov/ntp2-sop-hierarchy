module
public import OrderLaws.Queries
public import OrderLaws.Transfer

/-!
# Quantifier elimination in the expanded language

A finite disjunction of complete assignments to atomic formulas suffices.
The equivalence is expressed by a sentence of the theory so it holds in
models of arbitrary cardinality. This is a semantic construction of the
disjunction, not a decision procedure.
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open FirstOrder FirstOrder.Language
open scoped Classical

namespace QE
variable {α β : Type} {L : Language.{0,0}}

theorem qf_inf [Finite β] {f : β → L.Formula α} (h : ∀ i, (f i).IsQF) :
    (Formula.iInf f).IsQF := by
  let := Fintype.ofFinite β
  have aux (l : List β) : ((l.map f).foldr (· ⊓ ·) ⊤).IsQF := by
    induction l with
    | nil => exact BoundedFormula.IsQF.top
    | cons i l ih => exact (h i).inf ih
  exact aux Finset.univ.toList

theorem qf_sup [Finite β] {f : β → L.Formula α} (h : ∀ i, (f i).IsQF) :
    (Formula.iSup f).IsQF := by
  let := Fintype.ofFinite β
  have aux (l : List β) : ((l.map f).foldr (· ⊔ ·) ⊥).IsQF := by
    induction l with
    | nil => exact BoundedFormula.isQF_bot
    | cons i l ih => exact (h i).sup ih
  exact aux Finset.univ.toList

variable [Finite α]

def accepted (φ : LStar.Formula α) (k : ℕ) : Set (Query α k → Prop) :=
  {q | ∃ (D : Diagram) (u : α → ℕ), D.Rich ∧ answers D u k = q ∧ D.truth φ u}

def normal (φ : LStar.Formula α) (k : ℕ) : LStar.Formula α :=
  Formula.iSup fun q : ↥(accepted φ k) =>
    Formula.iInf fun i => Transfer.literal (q.1 i) (atom i)

theorem qf (φ : LStar.Formula α) (k : ℕ) : (normal φ k).IsQF := by
  apply qf_sup
  intro q
  apply qf_inf
  intro i
  unfold Transfer.literal
  split
  · exact (atomic _).isQF
  · exact (atomic _).isQF.not

theorem correct {φ : LStar.Formula α} {k : ℕ} (h : Diagram.LocalAt φ k)
    (D : Diagram) (hd : D.Rich) (u : α → ℕ) :
    D.truth φ u ↔ D.truth (normal φ k) u := by
  let := D.expansion
  change D.truth φ u ↔ (normal φ k).Realize u
  simp only [normal,Formula.realize_iSup,Formula.realize_iInf,Transfer.literal_iff]
  constructor
  · intro ht
    exact ⟨⟨_,D,u,hd,rfl,ht⟩,fun i => atom_iff i⟩
  · rintro ⟨⟨q,E,v,he,hq,ht⟩,e⟩
    have eq : answers D u k = q :=
      funext fun i => propext ((atom_iff (D := D) (u := u) i).symm.trans (e i))
    exact (determined h hd he (eq.trans hq.symm)).mpr ht

def close (φ : L.Formula α) : L.Sentence :=
  (φ.relabel (Sum.inr : α → Empty ⊕ α)).iAlls α

theorem close_iff {M : Type*} [L.Structure M] (φ : L.Formula α) :
    M ⊨ close φ ↔ ∀ x : α → M, φ.Realize x := by
  simp only [close,Sentence.Realize,Formula.realize_iAlls,Formula.realize_relabel]
  rfl

end QE

/-- A single sentence states the equivalence for all tuples. -/
theorem exampleExpansion_qe_mem {α : Type} [Finite α] (φ : LStar.Formula α) :
    ∃ ψ : LStar.Formula α, ψ.IsQF ∧ QE.close (φ.iff ψ) ∈ exampleExpansion := by
  obtain ⟨k,hk⟩ := Diagram.local_bounded φ
  let ψ := QE.normal φ k
  have mem : QE.close (φ.iff ψ) ∈ exampleExpansion := by
    intro D hd
    let := D.expansion
    change ℕ ⊨ QE.close (φ.iff ψ)
    exact (QE.close_iff _).mpr fun v => Formula.realize_iff.mpr (QE.correct hk D hd v)
  exact ⟨ψ,QE.qf _ _,mem⟩

/-- Quantifier elimination for T* in its own first-order language. -/
theorem exampleExpansion_qe {α : Type} [Finite α] (φ : LStar.Formula α) :
    ∃ ψ : LStar.Formula α, ψ.IsQF ∧ ∀ (M : Type*) [LStar.Structure M] [M ⊨ exampleExpansion]
      (v : α → M), φ.Realize v ↔ ψ.Realize v := by
  obtain ⟨ψ,qf,mem⟩ := exampleExpansion_qe_mem φ
  refine ⟨ψ,qf,?_⟩
  intro M s hm v
  have h : M ⊨ QE.close (φ.iff ψ) := exampleExpansion.realize_sentence_of_mem mem
  exact Formula.realize_iff.mp ((QE.close_iff _).mp h v)

end OrderLaws
end
end
