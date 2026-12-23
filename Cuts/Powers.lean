module
public import Cuts.OrderStatement
public import Cuts.Compact

/-!
Ultrapowers with arbitrary index sets. Two applications are compactness
over the finite subsets of a set of formulas and the construction of
sequences indexed by arbitrary linear orders.
-/

open FirstOrder FirstOrder.Language Filter
namespace SimplicityViaCuts
@[expose] public section
namespace Power
variable {L : Language.{0,0}} {M α β δ I J : Type} [L.Structure M]
    (w : Ultrafilter J)

abbrev Model (w : Ultrafilter J) (M : Type) :=
  w.toFilter.Product (fun _ => M)

def tuple (v : J → α → M) : α → Model w M := fun i => ((fun j => v j i) : Model w M)

theorem represents (x : α → Model w M) : ∃ v : J → α → M, tuple w v = x := by
  choose f hf using fun i => Quotient.exists_rep (s := w.toFilter.productSetoid (fun _ => M)) (x i)
  exact ⟨fun j i => f i j,funext hf⟩

variable [Nonempty M]

theorem realize (φ : L.Formula α) (v : J → α → M) :
    φ.Realize (tuple w v) ↔ ∀ᶠ j in w, φ.Realize (v j) :=
  Ultraproduct.realize_formula_cast (M := fun _ => M) (u := w) φ (fun i j => v j i)

theorem holds (φ : L.Formula (α ⊕ β)) (x : J → α → M) (y : J → β → M) :
    Holds φ (tuple w x) (tuple w y) ↔ ∀ᶠ j in w, Holds φ (x j) (y j) := by
  unfold Holds
  have he : Sum.elim (tuple w x) (tuple w y) = tuple w (fun j => Sum.elim (x j) (y j)) := by
    funext i
    cases i <;> rfl
  rw [he]
  exact realize _ _ _

noncomputable def embed (L : Language.{0,0}) [L.Structure M] :
    M ↪ₑ[L] Model w M where
  toFun x := ((fun _ : J => x) : Model w M)
  map_formula' := @fun _ φ v =>
    (realize w φ (fun _ => v)).trans eventually_const

theorem model (T : L.Theory) [M ⊨ T] : Model w M ⊨ T :=
  ((embed w L (M := M)).theory_model_iff T).mp inferInstance

/-- An ultrafilter on finite subsets containing every final segment. -/
noncomputable def fine (δ : Type) := Ultrafilter.of (atTop : Filter (Finset δ))

theorem contains (d : δ) : ∀ᶠ s in (fine δ).toFilter, d ∈ s :=
  ((eventually_ge_atTop ({d} : Finset δ)).filter_mono (Ultrafilter.of_le _)).mono
    fun _ hs => hs (Finset.mem_singleton_self _)

theorem finite_implication {φ : δ → L.Formula (α ⊕ β)}
    {a b : β → M} (he : ∀ (N : Type) [L.Structure N] (e : M ↪ₑ[L] N) (x : α → N),
      Section φ x (e ∘ a) → Section φ x (e ∘ b)) (d : δ) :
    ∃ s : Finset δ, ∀ x, (∀ j ∈ s, Holds (φ j) x a) → Holds (φ d) x b := by
  classical
  by_contra no
  push Not at no
  choose x hx hn using no
  let u := fine δ
  have ha : Section φ (tuple u x) (embed u L ∘ a) := fun j =>
    (holds u (φ j) x (fun _ => a)).mpr ((contains j).mono fun s hs => hx s j hs)
  have hb := he _ (embed u L) (tuple u x) ha d
  obtain ⟨s,hs⟩ := ((holds u (φ d) x (fun _ => b)).mp hb).exists
  exact hn s hs

end Power
end
end SimplicityViaCuts
