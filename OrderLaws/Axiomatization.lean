module
public import OrderLaws.Schemes

/-!
# Countable models of the two axiom schemes

On ℕ the two schemes coincide with the condition used in the construction.
The proof extends a bijection of finite sets to a permutation of ℕ.
-/

@[expose] public section
noncomputable section
namespace OrderLaws.Diagram
open FirstOrder FirstOrder.Language Schemes
open scoped Classical

variable {D : Diagram}

theorem Rich.universal (h : D.Rich) :
    letI := D.expansion
    ℕ ⊨ Schemes.universal := by
  let := D.expansion
  constructor
  rintro _ ⟨Q,S,n,hf,_,hs,fail,rfl⟩
  apply (forbid_iff Q S n).mpr
  intro u hu
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair Subtype.val u Subtype.val_injective
    (diagram_inj Q S n u hu)
  have eq : p ∘ Subtype.val = u := funext hp
  rw [← eq] at hu
  have al := (realized_diagram Q S n D p).mp hu
  have fin := Set.finite_coe_iff.mp hf
  have r := ((h.pull p).1 S fin).rule n
  have g : Q.Rule S n := r.copy fun i hi => (al i hi).symm.weak
  exact fail (g S · fin (Set.Subset.refl _) hs)

theorem Rich.extensions (h : D.Rich) :
    letI := D.expansion
    ℕ ⊨ Schemes.extensions := by
  let := D.expansion
  constructor
  rintro _ ⟨Q,S,A,n,hf,hg,_,req,rfl⟩
  apply (extend_iff Q S A n req.inside).mpr
  intro u hu
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair Subtype.val u Subtype.val_injective
    (diagram_inj Q A n u hu)
  have eq : p ∘ Subtype.val = u := funext hp
  rw [← eq] at hu
  have al := (realized_diagram Q A n D p).mp hu
  obtain ⟨q,hq,ht⟩ := (h.pull p).2 Q S A n req al
  refine ⟨(q.trans p) ∘ Subtype.val,(realized_reduced Q S n D _).mpr ht,?_⟩
  intro a
  exact (congrArg p (hq a a.2)).trans (hp a)

theorem Rich.model (h : D.Rich) :
    letI := D.expansion
    ℕ ⊨ axioms := by
  let := D.expansion
  exact Theory.Model.union h.universal h.extensions

theorem universal_viable (h : letI := D.expansion; ℕ ⊨ universal)
    (S : Set ℕ) (hs : S.Finite) : D.Viable S := by
  let := D.expansion
  apply viable_of_rules hs
  intro n C A hf _ hc ha
  let := Set.finite_coe_iff.mpr hf
  have pos : 0 < n := ((Set.ncard_pos hf).mpr (Set.nonempty_of_ssubset' ha)).trans_le hc
  have ok : condition D C n := by
    by_contra fail
    have bad : ℕ ⊨ forbid D C n :=
      h.realize_of_mem _ ⟨D,C,n,inferInstance,pos,hc,fail,rfl⟩
    exact (forbid_iff D C n).mp bad Subtype.val
      ((diagram_iff D C n D).mpr fun _ _ => Alike.refl ..)
  exact ok A ha

theorem model_iff_rich (D : Diagram) :
    letI := D.expansion
    ℕ ⊨ axioms ↔ D.Rich := by
  let := D.expansion
  refine ⟨fun h => ?_,Rich.model⟩
  obtain ⟨u,e⟩ := Theory.model_union_iff.mp h
  refine ⟨universal_viable u,?_⟩
  intro Q S A n req agree
  by_cases hn : 0 < n
  · let := req.finite.fintype
    let := (req.finite.subset req.inside).fintype
    have ext : ℕ ⊨ Schemes.extend Q S A n :=
      e.realize_of_mem _ ⟨Q,S,A,n,inferInstance,inferInstance,hn,req,rfl⟩
    obtain ⟨v,hv,fix⟩ := (extend_iff Q S A n req.inside).mp ext Subtype.val
      ((diagram_iff Q A n D).mpr agree)
    obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair Subtype.val v Subtype.val_injective
      (reduced_inj Q S n v hv)
    have eq : p ∘ Subtype.val = v := funext hp
    rw [← eq] at hv
    exact ⟨p,fun x hx => (hp _).trans (fix ⟨x,hx⟩),(realized_reduced Q S n D p).mp hv⟩
  · exact ⟨Equiv.refl _,fun _ _ => rfl,fun _ lt => (hn (Nat.zero_lt_of_lt lt)).elim⟩

end OrderLaws.Diagram
end
end
