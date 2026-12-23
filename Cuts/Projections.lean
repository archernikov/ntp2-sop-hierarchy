module
public import Cuts.Arity

/-!
Projection to the finitely many object coordinates used by a
separating formula. Arbitrary first-order formulas use only finitely
many variables. This also gives finite codes for all parameter tuples.
-/
open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section
variable {L : Language.{0,0}} {M α β : Type} [L.Structure M]

theorem Def.depends {P : (α → M) → Prop} (h : Def L P) :
    ∃ s : Finset α, ∀ v w, (∀ i ∈ s, v i = w i) → (P v ↔ P w) := by
  classical
  obtain ⟨φ,hφ⟩ := h
  refine ⟨φ.freeVarFinset,fun v w e => (hφ v).symm.trans (Iff.trans ?_ (hφ w))⟩
  have g (a : α → M) (ha : ∀ i ∈ φ.freeVarFinset, v i = a i) :
      (φ.restrictFreeVar Subtype.val).Realize v default ↔ φ.Realize a :=
    BoundedFormula.realize_restrictFreeVar a (fun i => ha _ i.property)
  exact (g v (fun _ _ => rfl)).symm.trans (g w e)

theorem Fam.depends {P : (α → M) → (β → M) → Prop} (h : Fam L P) :
    ∃ (s : Finset α) (t : Finset β), ∀ x y a b, (∀ i ∈ s, x i = y i) →
      (∀ i ∈ t, a i = b i) → (P x a ↔ P y b) := by
  obtain ⟨u,hu⟩ := (h.app Sum.inl Sum.inr).depends
  refine ⟨u.preimage Sum.inl Sum.inl_injective.injOn,u.preimage Sum.inr Sum.inr_injective.injOn,
    fun x y a b he hf => hu (Sum.elim x a) (Sum.elim y b) ?_⟩
  rintro (i|i) hi
  · exact he i (Finset.mem_preimage.mpr hi)
  · exact hf i (Finset.mem_preimage.mpr hi)

def Projection (s : Finset α) (P : (α → M) → (β → M) → Prop)
    (x : s → M) (a : β → M) := ∃ z, z ∘ Subtype.val = x ∧ P z a

theorem Fam.projection [Nonempty M] {P : (α → M) → (β → M) → Prop}
    (h : Fam L P) (s : Finset α) : Uniform L (Projection s P) := by
  classical
  obtain ⟨u,v,hp⟩ := h.depends
  let r (i : α) := if hi : i ∈ u then some (⟨i,hi⟩ : u) else none
  let t (j : β) := if hj : j ∈ v then some (⟨j,hj⟩ : v) else none
  let fill (x : s → M) (z : Option u → M) (i : α) :=
    if hi : i ∈ s then x ⟨i,hi⟩ else z (r i)
  let Q (x : s → M) (a : Option v → M) := ∃ z, P (fill x z) (a ∘ t)
  have hq : Fam L Q := by
    apply Fam.mk
    apply Def.ex
    let f := fun i : α => if hi : i ∈ s then
      (Sum.inl (Sum.inl (⟨i,hi⟩ : s)) : (s ⊕ Option v) ⊕ Option u) else Sum.inr (r i)
    refine (h.app f (Sum.inl ∘ Sum.inr ∘ t)).congr fun a => ?_
    have e : a ∘ f = fill ((a ∘ Sum.inl) ∘ Sum.inl) (a ∘ Sum.inr) := by
      funext i
      by_cases hi : i ∈ s <;> simp [f,fill,hi]
    rw [e]
    rfl
  let code := fun (a : β → M) (j : Option v) => Option.elim j (Classical.arbitrary M) (a ∘ Subtype.val : v → M)
  obtain ⟨φ,hφ⟩ := hq
  refine ⟨_,inferInstance,φ,code,fun x a => (hφ _ _).trans ?_⟩
  have ec (i) (hi : i ∈ v) : (code a ∘ t) i = a i := by simp [code,t,hi]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨fill x z,?_,(hp _ _ _ _ (fun _ _ => rfl) ec).mp hz⟩
    funext i
    simp [fill]
  · rintro ⟨z,rfl,hz⟩
    let w := fun a : Option u => Option.elim a (Classical.arbitrary M) (z ∘ Subtype.val)
    refine ⟨w,(hp _ z _ a ?_ ec).mpr hz⟩
    intro i hi
    by_cases hs : i ∈ s <;> simp [fill,w,r,hs,hi]

end
end SimplicityViaCuts
