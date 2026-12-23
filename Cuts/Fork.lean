module
public import Cuts.Walk

/-!
The two properties needed from a branching construction.
The labels along a walk are jointly consistent. Independent next
labels, sampled in order from a common starting state, are incompatible.
-/

open Filter
namespace SimplicityViaCuts
@[expose] public section
variable {X Y : Type}

def Apart (R : X → Y → Prop) (u v : Y) := ¬ ∃ x, R x u ∧ R x v

structure Fork (R : X → Y → Prop) where
  S : Type
  K : S → Ultrafilter S
  B : Ultrafilter S
  a : S → Y
  idem : Idem K
  stable : Stationary K B
  live : ∀ n, ∀ᶠ s in B.toFilter, ∀ᶠ p in (walk K n s).toFilter,
    ∃ x, ∀ t ∈ p.1, R x (a t)
  split : ∀ᶠ s in B.toFilter, ∀ᶠ u in (K s).toFilter, ∀ᶠ v in (K s).toFilter,
    Apart R (a u) (a v)

/-- Finite conjunction of instances. -/
def Bunch (R : X → Y → Prop) (d : ℕ) (x : X) (b : Fin d → Y) : Prop :=
  ∀ j, R x (b j)

noncomputable def pack [Nonempty Y] (d : ℕ) (b : List Y) (i : Fin d) :=
  if h : i.val < b.length then b[i.val] else Classical.arbitrary Y

theorem pack_iff [Nonempty Y] {d : ℕ} {b : List Y} (h : b.length = d) (P : Y → Prop) :
    (∀ i, P (pack d b i)) ↔ ∀ y ∈ b, P y := by
  subst d
  constructor
  · intro hp y hy
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hy
    simpa only [pack,dite_eq_left hi] using hp ⟨i,hi⟩
  · intro hp i
    simp only [pack,dite_eq_left i.isLt]
    exact hp _ (List.getElem_mem _)

end
end SimplicityViaCuts
