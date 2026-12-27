module
public import OrderLaws.Diagrams
public import OrderLaws.Canonical

/-!
# The axioms of the expanded theory

All finite diagrams can be indexed using a finite set of natural
numbers S. Undefined function values can be represented by any number
outside S. Only equations internal to S enter the two axiom schemes.
The probability inequalities decide which sentences to include.
-/

@[expose] public section
noncomputable section
namespace OrderLaws.Schemes
open FirstOrder FirstOrder.Language Diagram
open scoped Classical
variable (Q : Diagram) (S A : Set ℕ) (n : ℕ)

/-- The condition tested on S itself at level n. -/
def condition :=
  ∀ B : Set ℕ, B ⊂ S → Q.FreeAt n B S →
    ∃ ν : Law World, Q.Fresh B n ν ∧
      ∀ a ∈ pool S n, ¬ a.span ⊆ B → ν.ev (Q.delta a n) ≤ funds n - gap (funds n) S.ncard

def forbid [Finite ↥S] : LStar.Sentence := QE.close (diagram Q S n).not

def universal : LStar.Theory :=
  {σ | ∃ (D : Diagram) (C : Set ℕ) (m : ℕ) (hf : Finite ↥C),
    0 < m ∧ C.ncard ≤ m ∧ ¬condition D C m ∧ σ = @forbid D C m hf}

def position (s : ↥S) : ↥A ⊕ ↥(S \ A) :=
  if h : s.1 ∈ A then .inl ⟨_,h⟩ else .inr ⟨_,s.2,h⟩

variable [Finite ↥S] [Finite ↥A]

def extend : LStar.Sentence :=
  let := Set.finite_coe_iff.mpr ((Set.finite_coe_iff.mp (inferInstance : Finite ↥S)).sdiff
    (t := A))
  QE.close ((diagram Q A n).imp
    (((reduced Q S n).relabel (position S A)).iExs ↥(S \ A)))

def extensions : LStar.Theory :=
  {σ | ∃ (D : Diagram) (C B : Set ℕ) (m : ℕ) (hf : Finite ↥C) (hg : Finite ↥B),
    0 < m ∧ D.Request C B m ∧ σ = @extend D C B m hf hg}

def axioms : LStar.Theory := universal ∪ extensions

variable {M : Type*} [LStar.Structure M]

theorem forbid_iff :
    M ⊨ forbid Q S n ↔ ∀ u : ↥S → M, ¬(diagram Q S n).Realize u := by
  simp only [forbid,QE.close_iff,Formula.realize_not]

theorem extend_iff (ha : A ⊆ S) :
    M ⊨ extend Q S A n ↔
    ∀ u : ↥A → M, (diagram Q A n).Realize u →
      ∃ v : ↥S → M, (reduced Q S n).Realize v ∧ ∀ a : ↥A, v ⟨a,ha a.2⟩ = u a := by
  simp only [extend,QE.close_iff,Formula.realize_imp,Formula.realize_iExs,
    Formula.realize_relabel]
  constructor
  · intro h u hu
    obtain ⟨w,hw⟩ := h u hu
    refine ⟨_,hw,fun a => ?_⟩
    simp [position,a.property]
  · intro h u hu
    obtain ⟨v,hv,he⟩ := h u hu
    let w (s : ↥(S \ A)) := v ⟨s,s.2.1⟩
    have e : Sum.elim u w ∘ position S A = v := by
      ext s
      by_cases hs : s.1 ∈ A
      · simpa [position,hs] using (he ⟨s,hs⟩).symm
      · simp [position,hs,w]
    exact ⟨w,by rw [e]; exact hv⟩

end OrderLaws.Schemes
end
end
