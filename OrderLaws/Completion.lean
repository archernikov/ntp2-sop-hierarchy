module
public import OrderLaws.FiniteModels
public import Mathlib.ModelTheory.Ultraproducts

/-!
# Model completion

An ultraproduct of partial embeddings supplies an embedding of an
arbitrary model of the universal theory. Quantifier elimination gives
agreement over that model, and elementary embeddings between models
of the two schemes.
-/

@[expose] public section
noncomputable section
namespace OrderLaws.Schemes
open FirstOrder FirstOrder.Language Filter
open scoped Classical
universe u
variable {M : Type u} [s : LStar.Structure M]
variable {N : Type} [t : LStar.Structure N]

theorem embed_of_finite [Nonempty N] (hn : N ⊨ axioms)
    (h : ∀ (F : Finset M) (n : ℕ), ∃ g : M → N, Agrees F n g) :
    ∃ P : axioms.ModelType.{0,0,u}, Nonempty (M ↪[LStar] P) := by
  let I := Finset M × ℕ
  let U := Ultrafilter.of (atTop : Filter I)
  let P := U.toFilter.Product (fun _ => N)
  have hp : P ⊨ axioms := by
    constructor
    intro φ hφ
    apply (Ultraproduct.sentence_realize (u := U) (M := fun _ => N) φ).mpr
    exact Eventually.of_forall fun _ => hn.realize_of_mem φ hφ
  choose g hg using h
  let v (a : M) (i : I) := g i.1 i.2 a
  let e (a : M) : P := (v a : U.toFilter.Product (fun _ => N))
  have large (F : Finset M) (n : ℕ) : ∀ᶠ i : I in U, F ⊆ i.1 ∧ n < i.2 :=
    (eventually_ge_atTop ((F,n+1) : I)).filter_mono (Ultrafilter.of_le _)
  have inj : Function.Injective e := by
    intro a b eq
    have ev : ∀ᶠ i : I in U, v a i = v b i := Quotient.exact eq
    obtain ⟨i,⟨hF,_⟩,he⟩ := ((large {a,b} 0).and ev).exists
    exact (hg i.1 i.2).inj (hF (by simp : a ∈ ({a,b} : Finset M))) (hF (by simp)) he
  refine ⟨Theory.ModelType.of axioms P,⟨⟨⟨e,inj⟩,?_,?_⟩⟩⟩
  · intro n r z
    change Unary n at r
    cases r with
    | op a =>
      let y := s.funMap (Unary.op a) z
      change e y = Structure.funMap (L := LStar) (M := P) (Unary.op a) (e ∘ z)
      have eq := Ultraproduct.funMap_cast (M := fun _ => N) (u := U)
        (show LStar.Functions 1 from Unary.op a) (v ∘ z)
      apply Eq.trans _ eq.symm
      apply Quotient.sound
      change ∀ᶠ i : I in U, v y i = t.funMap (Unary.op a) (fun j => v (z j) i)
      filter_upwards [large {z 0,y} a.1] with i hi
      exact (hg i.1 i.2).func a hi.2 z (hi.1 (by simp)) (hi.1 (by simp [y]))
  · intro n r z
    change Predicate n at r
    cases r with
    | tag a ha =>
      let b : LStar.Relations a.ar := Predicate.tag a ha
      let φ : LStar.Formula (Fin a.ar) := Relations.formula b Term.var
      have eq := Ultraproduct.realize_formula_cast (M := fun _ => N) (u := U) φ (v ∘ z)
      simp only [φ,Formula.realize_rel] at eq
      apply eq.trans
      let F := (Set.finite_range z).toFinset
      have same : ∀ᶠ i : I in U, t.RelMap b (fun j => v (z j) i) ↔ s.RelMap b z := by
        filter_upwards [large F a.level] with i hi
        apply (hg i.1 i.2).rel a ha hi.2 z
        exact fun j => hi.1 ((Set.finite_range z).mem_toFinset.mpr ⟨j,rfl⟩)
      constructor
      · intro ht
        obtain ⟨i,hi,he⟩ := (ht.and same).exists
        exact he.mp hi
      · exact fun hs => same.mono fun _ e' => e'.mpr hs

theorem admits_extension [Nonempty M] (h : M ⊨ universal) :
    ∃ P : axioms.ModelType.{0,0,u}, Nonempty (M ↪[LStar] P) := by
  obtain ⟨D,hd⟩ := exists_rich
  let := D.expansion
  exact embed_of_finite hd.model (finite_copy h hd)

variable {P : Type*} {Q : Type*} [LStar.Structure P] [LStar.Structure Q]
variable {α : Type}

theorem qf_iff {φ : LStar.Formula α} (h : φ.IsQF) (f : M ↪[LStar] P) (v : α → M) :
    φ.Realize (f ∘ v) ↔ φ.Realize v := by
  have eq := h.realize_embedding f (v := v) (xs := default)
  rw [Unique.eq_default (f ∘ (default : Fin 0 → M))] at eq
  exact eq

variable [Finite α] [P ⊨ axioms] [Q ⊨ axioms]

theorem eliminate_over_base {φ ψ : LStar.Formula α} (h : ψ.IsQF)
    (equiv : QE.close (φ.iff ψ) ∈ exampleExpansion)
    (f : M ↪[LStar] P) (v : α → M) : φ.Realize (f ∘ v) ↔ ψ.Realize v := by
  have mem := (expansion_of_axioms (show P ⊨ axioms from inferInstance)).realize_of_mem _ equiv
  exact (Formula.realize_iff.mp ((QE.close_iff _).mp mem _)).trans (qf_iff h f v)

/-- Models of the two schemes agree over each common substructure. -/
theorem agree_over_base (f : M ↪[LStar] P) (g : M ↪[LStar] Q)
    (φ : LStar.Formula α) (v : α → M) :
    φ.Realize (f ∘ v) ↔ φ.Realize (g ∘ v) := by
  obtain ⟨ψ,h,e⟩ := exampleExpansion_qe_mem φ
  exact (eliminate_over_base h e f v).trans (eliminate_over_base h e g v).symm

/-- Any embedding between models of the two schemes is elementary. -/
def elementary (f : P ↪[LStar] Q) : P ↪ₑ[LStar] Q where
  toFun := f
  map_formula' := fun _ φ v => agree_over_base f (Embedding.refl LStar P) φ v

/-- The model completion property, with the base in any universe. -/
theorem model_completion (B : universal.ModelType.{0,0,u}) :
    (∃ P : axioms.ModelType.{0,0,u}, Nonempty (B ↪[LStar] P)) ∧
    ∀ (P Q : axioms.ModelType.{0,0,u}) (f : B ↪[LStar] P) (g : B ↪[LStar] Q)
      (n : ℕ) (φ : LStar.Formula (Fin n)) (v : Fin n → B),
      φ.Realize (f ∘ v) ↔ φ.Realize (g ∘ v) :=
  ⟨admits_extension (show B ⊨ universal from inferInstance),
    fun _ _ f g _ φ v => agree_over_base f g φ v⟩

end OrderLaws.Schemes
end
end
