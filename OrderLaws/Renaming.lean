module
public import OrderLaws.Growth

/-!
# Naming all vertices of a finite set from the new vertices
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open scoped Classical

def Mixed (a : Atom) (B C : Set ℕ) := ¬ a.span ⊆ B ∧ ¬ a.span ⊆ C

namespace Diagram
variable {D E : Diagram} {S A B C : Set ℕ} {μ : Law World} {n : ℕ} {a : Atom}

def Full (D : Diagram) (n : ℕ) (A S : Set ℕ) :=
  ∀ x ∈ S, x ∉ A → ∀ y ∈ S, x ≠ y → D.names n x y

theorem Full.covers (h : D.Full n A S) (hs : a.span ⊆ S) (ha : ¬a.span ⊆ A) :
    D.covers n a := by
  obtain ⟨x,hx,ha⟩ := Set.not_subset.mp ha
  exact ⟨x,hx,fun y hy ne => h x (hs hx) ha y (hs hy) ne⟩

theorem Full.retained {L R} (h : D.Full n A S) (ho : Admissible n S L)
    (ne : L.Nonempty) (act : D.Active n L R) : R ∩ unionSpan L ⊆ A := by
  intro x hx
  by_contra hxa
  obtain ⟨a,ha⟩ := ne
  obtain ⟨y,hy,hny⟩ := act.1 a ha
  have hxy : x ≠ y := by rintro rfl; exact hny hx.1
  have hu := span_le ha hy
  exact hny (act.2 x hx.2 hx.1 y hu (h x (ho.sub hx.2) hxa y (ho.sub hu) hxy))

theorem FreeAt.not_covered (h : D.FreeAt n B (B ∪ C)) (g : D.FreeAt n C (B ∪ C))
    (hs : a.span ⊆ B ∪ C) (hm : Mixed a B C) : ¬D.covers n a := by
  rintro ⟨x,hx,hn⟩
  have e (A) (f : D.FreeAt n A (B ∪ C)) (ha : x ∈ A) : a.span ⊆ A := by
    intro y hy
    by_cases hxy : x = y
    · exact hxy ▸ ha
    · exact f x ha y (hs hy) (hn y hy hxy)
  rcases hs hx with hb|hc
  · exact hm.1 (e B h hb)
  · exact hm.2 (e C g hc)

theorem mixed_cost (h : D.Legal (B ∪ C) μ) (hb : ∀ i ≤ n, D.FreeAt i B (B ∪ C))
    (hc : ∀ i ≤ n, D.FreeAt i C (B ∪ C)) (hv : a.valid) (hs : a.span ⊆ B ∪ C)
    (hm : Mixed a B C) : μ.ev (D.cost a) ≤ 2 * funds (n+1) := by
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

theorem fill (D : Diagram) (A : Set ℕ) (hf : S.Finite) (hb : S.ncard ≤ n) :
    ∃ E : Diagram, E.yes = D.yes ∧ E.Full n A S ∧ (∀ i, D.Inc E S i) ∧
      (∀ i j x, i ≠ n ∨ x ∈ A → E.f i j x = D.f i j x) ∧
      (∀ x ∈ S, x ∉ A → ∀ j, E.f n j x ∈ S) := by
  obtain ⟨g,hg,hg'⟩ := menu hf hb
  let F (i : ℕ) (j : Fin i) (x : ℕ) :=
    if h : i = n then (if x ∈ A then D.f i j x else g (Fin.cast h j) x)
    else D.f i j x
  let E : Diagram := ⟨F,D.yes⟩
  have keep (i j x) (h : i ≠ n ∨ x ∈ A) : E.f i j x = D.f i j x := by
    change F _ _ _ = _
    unfold F
    split
    · next e => rw [ite_eq_left (h.resolve_left (not_not.mpr e))]
    · rfl
  have add (x) (hx : x ∉ A) (j) : E.f n j x = g j x := by
    change F _ _ _ = _
    simp [F,hx]
  have full : E.Full n A S := by
    intro x _ hx y hy ne
    obtain ⟨j,hj⟩ := hg' y hy x
    exact ⟨ne,j,(add _ hx _).trans hj⟩
  refine ⟨E,rfl,full,?_,keep,fun x hx hn j => (add x hn j).symm ▸ hg x hx j⟩
  rintro i x hx y hy ⟨ne,j,hj⟩
  by_cases h : i ≠ n ∨ x ∈ A
  · exact ⟨ne,j,(keep _ _ _ h).trans hj⟩
  · push Not at h
    exact h.1.symm ▸ full x hx h.2 y hy ne

end Diagram
end OrderLaws
end
end
