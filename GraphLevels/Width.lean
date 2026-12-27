module
public import GraphLevels.Seed
public import Mathlib.Algebra.BigOperators.Fin

/-! # Choosing distinct intermediate vertices away from boundedly many images -/
@[expose] public section
noncomputable section
namespace OrderLaws.GraphLevels
open Diagram Atom

/-- At least m distinct common intermediate points. Read only the first m
entries of the parameter list. -/
def Paths {M : Type} (R : M → M → Prop) (m : ℕ) (x : M) (y : ℕ → M) :=
  ∃ v : Fin m → M, Function.Injective v ∧ ∀ i, R x (v i) ∧ ∀ j : Fin m, R (v i) (y j)

variable {m N n : ℕ} {R : ℕ → ℕ → Prop} {D : Diagram}

theorem Paths.down {M : Type} {R : M → M → Prop} {x y} (h : Paths R N x y) (le : m ≤ N) : Paths R m x y := by
  obtain ⟨v,hv,e⟩ := h
  let f := Fin.castLE le
  exact ⟨v ∘ f,hv.comp (fun _ _ h => Fin.ext (congrArg (@Fin.val N) h)),
    fun i => ⟨(e (f i)).1,fun j => (e (f i)).2 (f j)⟩⟩

def nextWidth (m : ℕ) := 2*m^2 + 4*m + 1

theorem width_gt (m : ℕ) : m < nextWidth m := by unfold nextWidth; omega

def images (D : Diagram) (n x : ℕ) :=
  Set.range (fun p : Σ i : Fin (n+1), Fin i.val => D.f p.1.val p.2 x)

theorem images_finite (D : Diagram) (n x : ℕ) : (images D n x).Finite :=
  Set.finite_range _

theorem images_mem {i x : ℕ} (h : i ≤ n) (j : Fin i) :
    D.f i j x ∈ images D n x :=
  ⟨⟨⟨i,Nat.lt_succ_of_le h⟩,j⟩,rfl⟩

theorem images_size (D : Diagram) (m x : ℕ) :
    (images D (2*m+1) x).ncard + m ≤ nextWidth m := by
  have c : Nat.card (Σ i : Fin (2*m+1+1), Fin i.val) + m = nextWidth m := by
    rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun i => i)]
    have e := Finset.sum_range_id_mul_two (2*m+1+1)
    rw [Nat.add_sub_cancel] at e
    unfold nextWidth
    nlinarith
  exact (Nat.add_le_add_right (range_bound _) m).trans_eq c

theorem choose_away {v : Fin N → ℕ} (hv : Function.Injective v)
    (hw : nextWidth m ≤ N) (x : ℕ) (D : Diagram) :
    ∃ w : Fin m → ℕ, Function.Injective w ∧
      ∀ i, w i ∈ Set.range v ∧ w i ∉ images D (2*m+1) x := by
  let A := Set.range v \ images D (2*m+1) x
  have hs : A.Finite := (Set.finite_range v).sdiff
  let := hs.fintype
  have hc : m ≤ A.ncard := by
    have h := Set.ncard_le_ncard_sdiff_add_ncard (Set.range v) _ (images_finite D (2*m+1) x)
    rw [Set.ncard_range_of_injective hv,Nat.card_fin] at h
    unfold A
    have e := images_size D m x
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := ↥A)
    (by rw [Fintype.card_fin,card_set]; exact hc)
  exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i => (e i).property⟩

end OrderLaws.GraphLevels
end
end
