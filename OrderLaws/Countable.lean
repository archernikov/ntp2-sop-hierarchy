module
public import OrderLaws.Axiomatization

/-!
# Passing from ℕ to arbitrary models

The expansion is countable and has no finite models. Downward
Löwenheim–Skolem therefore suffices to identify its consequences using
the characterization on ℕ.
-/

@[expose] public section
noncomputable section
namespace OrderLaws
open FirstOrder FirstOrder.Language
open scoped Classical Cardinal

theorem countable_symbols : Countable LStar.Symbols := by
  let F : Op ⊕ (Σ i : ℕ, ↥(fresh i)) → LStar.Symbols
    | .inl a => .inl ⟨_,Unary.op a⟩
    | .inr ⟨_,⟨t,h⟩⟩ => .inr ⟨_,Predicate.tag t
        (show t ∈ fresh t.level from (fresh_level h).symm ▸ h)⟩
  apply Function.Surjective.countable (f := F)
  rintro (⟨n,f⟩|⟨n,r⟩)
  · change Unary n at f
    cases f with
    | op a => exact ⟨.inl a,rfl⟩
  · change Predicate n at r
    cases r with
    | tag t h => exact ⟨.inr ⟨_,⟨t,h⟩⟩,rfl⟩

theorem countable_language : LStar.card ≤ ℵ₀ :=
  @Cardinal.mk_le_aleph0 _ countable_symbols

namespace Schemes
variable {M : Type*} [LStar.Structure M]

theorem empty_diagram (Q : Diagram) (n : ℕ) (u : ↥(∅ : Set ℕ) → M) :
    (diagram Q ∅ n).Realize u := by
  rw [diagram,Formula.realize_inf,reduced,Formula.realize_inf,distinct_iff,
    Formula.realize_inf]
  refine ⟨⟨fun {x} => x.2.elim,?_,?_⟩,?_⟩
  · rw [relations,Formula.realize_iInf]
    intro t
    obtain ⟨x,hx⟩ := Atom.supported (t.mem Subtype.val).1
    obtain ⟨s,_,_⟩ := (t.mem Subtype.val).2.2 hx
    exact s.2.elim
  all_goals
    simp only [equations,Formula.realize_iInf]
    intro i j x
    exact x.2.elim

theorem infinite_model (h : M ⊨ axioms) : Infinite M := by
  constructor
  intro hf
  let := Fintype.ofFinite M
  let n := Fintype.card M + 1
  let S : Set ℕ := Finset.range n
  have size : S.ncard = n := (Set.ncard_coe_finset _).trans (Finset.card_range _)
  let fin : S.Finite := (Finset.range n).finite_toSet
  let := fin.fintype
  let Q := Piece.start.D
  have req : Q.Request S ∅ n :=
    ⟨fin,size.le,Set.empty_subset _,
      fun i _ => (ordinary_valid (Law.pure natOrder) S).2 i,
      fun _ _ _ hx => hx.elim⟩
  have he : M ⊨ extend Q S ∅ n :=
    (Theory.model_union_iff.mp h).2.realize_of_mem _
      ⟨Q,S,∅,n,inferInstance,inferInstance,Nat.succ_pos _,req,rfl⟩
  obtain ⟨v,hv,_⟩ := (extend_iff Q S ∅ n req.inside).mp he _ (empty_diagram Q n
    (fun x => x.2.elim))
  have b := Fintype.card_le_of_injective v (reduced_inj Q S n v hv)
  rw [card_set,size] at b
  exact Nat.not_succ_le_self _ b

theorem presentation (s : LStar.Structure ℕ) : ∃ D : Diagram, D.expansion = s := by
  let D : Diagram :=
    ⟨fun i j a => s.funMap (Unary.op ⟨i,j⟩) (fun _ => a),
     fun a => if h : a.valid then s.RelMap (Predicate.tag a.tag h) a.arg else False⟩
  refine ⟨D,Structure.ext ?_ ?_⟩
  · funext n f x
    change Unary n at f
    cases f with
    | op a =>
      change s.funMap (Unary.op a) (fun _ => x 0) = s.funMap (Unary.op a) x
      exact congrArg _ (funext fun i => congrArg x (Subsingleton.elim 0 i))
  · funext n r x
    change Predicate n at r
    cases r with
    | tag t h =>
      change (if h' : t.valid then s.RelMap (Predicate.tag t h') x else False) = _
      rw [dite_eq_left h]

theorem nat_model (s : LStar.Structure ℕ) (h : ℕ ⊨ axioms) : ℕ ⊨ exampleExpansion := by
  obtain ⟨D,rfl⟩ := presentation s
  let := D.expansion
  have hd := (D.model_iff_rich).mp h
  rw [← hd.expansion_eq]
  exact model_completeTheory

theorem expansion_of_axioms (h : M ⊨ axioms) : M ⊨ exampleExpansion := by
  let := infinite_model h
  obtain ⟨N,⟨f⟩,hn⟩ := exists_elementaryEmbedding_card_eq_of_le LStar M Cardinal.aleph0.{0} le_rfl
    (by simpa using countable_language) (by simp)
  obtain ⟨e⟩ := Cardinal.eq.mp (hn.trans Cardinal.mk_nat.symm)
  let s := e.inducedStructure (L := LStar)
  let g := (e.inducedStructureEquiv (L := LStar)).toElementaryEmbedding
  apply (f.theory_model_iff _).mp
  apply (g.theory_model_iff _).mpr
  exact nat_model s ((g.theory_model_iff _).mp ((f.theory_model_iff _).mpr h))

theorem model_iff : M ⊨ axioms ↔ M ⊨ exampleExpansion := by
  refine ⟨expansion_of_axioms,fun h => h.mono ?_⟩
  intro σ hs D hd
  exact hd.model.realize_of_mem σ hs

theorem axioms_complete : axioms.IsComplete := by
  obtain ⟨D,h⟩ := exists_rich
  let := D.expansion
  let := h.model
  refine ⟨⟨Theory.ModelType.of _ ℕ⟩,fun φ => ?_⟩
  have imp (ψ : LStar.Sentence) (hh : exampleExpansion ⊨ᵇ ψ) : axioms ⊨ᵇ ψ := by
    apply Theory.models_sentence_iff.mpr
    intro M
    let := expansion_of_axioms (show M ⊨ axioms from inferInstance)
    exact hh.realize_sentence M
  exact (exampleExpansion_complete.2 φ).imp (imp _) (imp _)

end Schemes
open Schemes

/-- T* is the set of consequences of the universal and extension axioms. -/
theorem exampleExpansion_iff (φ : LStar.Sentence) :
    φ ∈ exampleExpansion ↔ axioms ⊨ᵇ φ := by
  obtain ⟨D,h⟩ := exists_rich
  let := D.expansion
  let := h.model
  rw [← h.expansion_eq]
  exact axioms_complete.realize_sentence_iff φ ℕ

/-- T is the theory in the single binary relation R obtained from the
two axiom schemes of T* by taking graph consequences. -/
theorem exampleTheory_iff (φ : G.Sentence) :
    φ ∈ exampleTheory ↔ axioms ⊨ᵇ includeGraph.onSentence φ :=
  exampleExpansion_iff _

end OrderLaws
end
end
