module
public import OrderLaws.Law

/-!
# Merging two strict linear orders

On one side keep the second order, on its complement keep the first.
For a point of the complement place its cut as late as possible subject
to the given comparisons with the common set.
-/

@[expose] public section
noncomputable section
namespace OrderLaws
variable {V Ω : Type}

/-- Amalgamation of individual outcomes. -/
def View.Pastes (F : View V Ω) :=
  ∀ (A B : Set V) (x y : Ω), F.same (A ∩ B) x y →
    ∃ z, F.same A z x ∧ F.same B z y

structure Arrangement (V : Type) where
  lt : V → V → Prop
  irr : ∀ x, ¬ lt x x
  tr : ∀ {x y z}, lt x y → lt y z → lt x z
  tot : ∀ {x y}, x ≠ y → lt x y ∨ lt y x

namespace Arrangement
variable (r s : Arrangement V)

theorem asym {x y : V} (h : r.lt x y) (h' : r.lt y x) : False :=
  r.irr x (r.tr h h')

def view (V : Type) : View V (Arrangement V) where
  same A r s := ∀ a ∈ A, ∀ b ∈ A, r.lt a b ↔ s.lt a b
  eqv _ := ⟨fun _ _ _ _ _ => Iff.rfl,
    fun h _ ha _ hb => (h _ ha _ hb).symm,
    fun h g _ ha _ hb => (h _ ha _ hb).trans (g _ ha _ hb)⟩
  mono h e _ ha _ hb := e _ (h ha) _ (h hb)

variable (A B : Set V)

def cut (x y : V) := ∃ c ∈ A ∩ B, r.lt x c ∧ (c = y ∨ s.lt c y)

def spliceLt (x y : V) : Prop := by
  classical
  exact if x ∈ B then (if y ∈ B then s.lt x y else ¬ r.cut s A B y x)
    else (if y ∈ B then r.cut s A B x y else r.lt x y)

variable (agree : (view V).same (A ∩ B) r s)

private theorem left {x y z : V} (h : r.lt x y) (k : r.cut s A B y z) :
    r.cut s A B x z := by
  obtain ⟨c,hc,hy,hz⟩ := k
  exact ⟨c,hc,r.tr h hy,hz⟩

private theorem right {x y z : V} (h : r.cut s A B x y) (k : s.lt y z) :
    r.cut s A B x z := by
  obtain ⟨c,hc,hx,hc'⟩ := h
  refine ⟨c,hc,hx,Or.inr ?_⟩
  rcases hc' with rfl|hcy
  · exact k
  · exact s.tr hcy k

private theorem crossLeft {x y z : V} (h : r.cut s A B x y)
    (k : ¬r.cut s A B z y) : r.lt x z := by
  by_cases e : x = z
  · exact (k (e ▸ h)).elim
  exact (r.tot e).resolve_right fun h' => k (r.left s A B h' h)

private theorem crossRight {x y z : V} (h : ¬r.cut s A B y x)
    (k : r.cut s A B y z) : s.lt x z := by
  by_cases e : x = z
  · exact (h (e.symm ▸ k)).elim
  exact (s.tot e).resolve_right fun k' => h (r.right s A B k k')

def splice : Arrangement V where
  lt := r.spliceLt s A B
  irr := by
    intro x
    by_cases hx : x ∈ B <;> simp [spliceLt, hx, r.irr, s.irr]
  tr := by
    intro x y z
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> by_cases hz : z ∈ B <;>
      simp only [spliceLt,hx,hy,hz,ite_true,ite_false]
    · exact fun h k => s.tr h k
    · exact fun h k e => k (r.right s A B e h)
    · exact fun h k => r.crossRight s A B h k
    · exact fun h k e => h (r.left s A B k e)
    · exact fun h k => r.right s A B h k
    · exact fun h k => r.crossLeft s A B h k
    · exact fun h k => r.left s A B h k
    · exact fun h k => r.tr h k
  tot := by
    intro x y h
    by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;>
      simp only [spliceLt,hx,hy,ite_true,ite_false]
    · exact s.tot h
    · exact Or.symm (Classical.em _)
    · exact Classical.em _
    · exact r.tot h

include agree in
theorem cut_iff {x y : V} (hy : y ∈ A ∩ B) : r.cut s A B x y ↔ r.lt x y := by
  constructor
  · rintro ⟨c,hc,hx,rfl|hcy⟩
    · exact hx
    · exact r.tr hx ((agree c hc y hy).mpr hcy)
  · exact fun h => ⟨y,hy,h,Or.inl rfl⟩

theorem pastes (V : Type) : (view V).Pastes := by
  intro A B r s h
  refine ⟨r.splice s A B,?_,?_⟩
  · intro x hx y hy
    by_cases px : x ∈ B <;> by_cases py : y ∈ B <;>
      simp only [splice,spliceLt,px,py,ite_true,ite_false]
    · exact (h x ⟨hx,px⟩ y ⟨hy,py⟩).symm
    · rw [r.cut_iff s A B h ⟨hx,px⟩]
      have ne : x ≠ y := fun e => py (e ▸ px)
      exact ⟨fun a => (r.tot ne).resolve_right a,fun a b => r.asym a b⟩
    · exact r.cut_iff s A B h ⟨hy,py⟩
  · intro x hx y hy
    simp only [splice,spliceLt,hx,hy,ite_true]

end Arrangement
end OrderLaws
end
end
