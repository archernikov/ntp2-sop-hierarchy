module
public import OrderLaws.Coupling
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card

/-!
# Restricted orders

The finite set of orders on the overlap is represented by the range of
the restriction map. A sorted enumeration determines a member uniquely.
-/
@[expose] public section
noncomputable section
namespace OrderLaws
variable {V Ω : Type}

namespace View
variable (F : View V Ω)

/-- Match the first law exactly and keep the second up to the sum of
the discrepancies on the common finite partition. -/
theorem glue (p : F.Pastes) (A B : Set V) {K : Type} [Fintype K] [DecidableEq K]
    (q : Ω → K) (hq : ∀ x y, F.same (A ∩ B) x y ↔ q x = q y)
    {μ ν : Law Ω} {ε : ℝ} (hm : ∀ k, |μ.mass q k - ν.mass q k| ≤ ε) :
    ∃ η, F.SameLaw A μ η ∧ ∀ f, F.Local B f → (∀ x, |f x| ≤ 1) →
      η.ev f ≤ ν.ev f + Fintype.card K * ε := by
  have sel (x y : Ω) : ∃ z, q x = q y → F.same A z x ∧ F.same B z y := by
    by_cases he : q x = q y
    · obtain ⟨z,hz⟩ := p A B x y ((hq x y).mpr he)
      exact ⟨z,fun _ => hz⟩
    · exact ⟨x, fun e => (he e).elim⟩
  choose g hg using sel
  exact ⟨μ.transport q ν g, fun f hf =>
      μ.transport_left q ν g f (fun x y hxy => hf (hg x y hxy).1),
    fun f hf b => μ.transport_right q ν g hm f b (fun x y hxy => hf (hg x y hxy).2)⟩

end View
namespace Arrangement

def code (A : Set V) (x : Arrangement V) : ↥A → ↥A → Prop :=
  fun i j => x.lt i.val j.val

abbrev Orders (A : Set V) := ↥(Set.range (code A))

def restrict (A : Set V) (r : Arrangement V) : Orders A := ⟨code A r,r,rfl⟩

theorem restrict_eq (A : Set V) (x y : Arrangement V) :
    (view V).same A x y ↔ restrict A x = restrict A y := by
  rw [← Subtype.val_inj]
  constructor
  · intro h
    exact funext fun i => funext fun j => propext (h _ i.2 _ j.2)
  · intro h i hi j hj
    exact Iff.of_eq (congrFun (congrFun h ⟨i,hi⟩) ⟨j,hj⟩)

variable {A : Set V} [Fintype ↥A]

theorem enumeration (k : Orders A) :
    ∃ e : Fin (Fintype.card ↥A) ≃ ↥A, ∀ i j, k.val (e i) (e j) ↔ i < j := by
  classical
  obtain ⟨_,r,rfl⟩ := k
  let : IsStrictTotalOrder ↥A (code A r) :=
    { irrefl := fun x => r.irr x.val
      trans := fun _ _ _ => r.tr
      trichotomous := by
        intro a b hab hba
        by_contra h
        exact (r.tot (fun h' => h (Subtype.ext h'))).elim hab hba }
  let := linearOrderOfSTO (code A r)
  let e := Fintype.orderIsoFinOfCardEq ↥A rfl
  exact ⟨e.toEquiv, fun _ _ => e.lt_iff_lt⟩

open scoped Classical in
theorem order_count (A : Set V) [Fintype ↥A] [Fintype (Orders A)] :
    Fintype.card (Orders A) ≤ A.ncard.factorial := by
  choose e he using enumeration (A := A)
  have hinj : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    ext a b
    obtain ⟨i,rfl⟩ := (e x).surjective a
    obtain ⟨j,rfl⟩ := (e x).surjective b
    rw [he, h, he]
  have h := Fintype.card_le_of_injective e hinj
  rw [Fintype.card_equiv (Fintype.equivFin ↥A).symm, Fintype.card_fin,
      ← Nat.card_eq_fintype_card (α := ↥A), Nat.card_coe_set_eq] at h
  exact h

end Arrangement
end OrderLaws
end
end
