module
public import OrderLaws.Restriction

/-!
# Naming all vertices of a finite set from the new vertices
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open scoped Classical

def signCost (p : Prop) (a : Atom) (o : World) := if p then a.pay o else -a.pay o

def ordinary (μ : Law World) (a : Atom) := μ.ev a.pay ≤ 0

theorem sign_ordinary (μ : Law World) (a : Atom) :
    μ.ev (signCost (ordinary μ a) a) ≤ 0 := by
  unfold signCost
  by_cases h : ordinary μ a
  · simpa only [h, ite_true] using (show μ.ev a.pay ≤ 0 from h)
  · simp only [h,ite_false,Law.ev_neg]
    exact neg_nonpos.mpr (le_of_not_ge h)

namespace Diagram
variable {D E : Diagram} {S A B C : Set ℕ} {μ : Law World} {n : ℕ} {a : Atom}

def Full (D : Diagram) (n : ℕ) (A S : Set ℕ) :=
  ∀ x ∈ S, x ∉ A → ∀ y ∈ S, x ≠ y → D.names n x y

theorem Full.covers (h : D.Full n A S) (hs : a.span ⊆ S) (ha : ¬a.span ⊆ A) :
    D.covers n a := by
  obtain ⟨x,hx,ha⟩ := Set.not_subset.mp ha
  exact ⟨x,hx,fun y hy ne => h x (hs hx) ha y (hs hy) ne⟩

theorem FreeAt.not_covered (h : D.FreeAt n B (B ∪ C)) (g : D.FreeAt n C (B ∪ C))
    (hs : a.span ⊆ B ∪ C) (hm : Mixed a B C) : ¬D.covers n a := by
  rintro ⟨x,hx,hn⟩
  rcases hs hx with hb|hc
  · exact hm.1 (h.support hs hb hn)
  · exact hm.2 (g.support hs hc hn)

theorem mixed_cost (h : D.Legal (B ∪ C) μ) (hb : ∀ i ≤ n, D.FreeAt i B (B ∪ C))
    (hc : ∀ i ≤ n, D.FreeAt i C (B ∪ C)) (hv : a.valid) (hs : a.span ⊆ B ∪ C)
    (hm : Mixed a B C) : μ.ev (D.cost a) ≤ funds (n+1) := by
  have e : D.before a (n+1) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    simp [credit,(hb i hi').not_covered (hc i hi') hs hm]
  simpa only [limitAt,e,zero_add] using h.1 a hv hs (n+1)

theorem menu (hf : S.Finite) (hb : S.ncard ≤ n) :
    ∃ g : Fin n → ℕ → ℕ, (∀ x ∈ S, ∀ j, g j x ∈ S) ∧
      ∀ y ∈ S, ∀ x, ∃ j, g j x = y := by
  let := hf.fintype
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥S) (β := Fin n)
    (by rw [card_set,Fintype.card_fin]; exact hb)
  let g (i : Fin n) (x : ℕ) := if h : i ∈ Set.range e then h.choose.val else x
  refine ⟨g,?_,?_⟩
  · intro x hx j
    unfold g
    split
    · exact Subtype.property _
    · exact hx
  · intro y hy x
    have h : e ⟨y,hy⟩ ∈ Set.range e := ⟨_,rfl⟩
    refine ⟨e ⟨y,hy⟩,?_⟩
    unfold g
    rw [dite_eq_left h]
    exact congrArg Subtype.val (e.injective h.choose_spec)

end Diagram
end OrderLaws
end
end
