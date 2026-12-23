module
public import Cuts.Walk
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Topology.Algebra.Semigroup

/-!
A stationary walk on the tree of finite sequences. We use the Ellis
idempotent lemma in the compact left ideal of distributions whose last
letter is sampled from a fixed nonprincipal ultrafilter. This last
condition is what makes it possible to extract an array of siblings.
-/
open Filter
namespace SimplicityViaCuts.Tree
@[expose] public section
abbrev Node := List ℕ

structure Motion where
  K : Node → Ultrafilter Node
  idem : Idem K
  children : ∀ (s : Node) (P : Node → Prop), (∀ᶠ t in K s, P t) →
    ∃ u : Node, s <+: u ∧ ∀ᶠ i in (hyperfilter ℕ).toFilter, P (u ++ [i])
  extends_node : ∀ s, ∀ᶠ t in (K s).toFilter, s <+: t

section
local instance : Semigroup (List ℕ) where
  mul := List.append
  mul_assoc := List.append_assoc

attribute [local instance] Ultrafilter.mul Ultrafilter.semigroup

theorem motion_exists : Nonempty Motion := by
  let u : Ultrafilter Node := (hyperfilter ℕ).map fun i => [i]
  let J : Set (Ultrafilter Node) := Set.range (fun q => q * u)
  have hc : IsCompact J := isCompact_range (Ultrafilter.continuous_mul_left u)
  have hmul : ∀ x ∈ J, ∀ y ∈ J, x * y ∈ J := by
    rintro x _ _ ⟨y,rfl⟩
    exact ⟨x*y,mul_assoc _ _ _⟩
  obtain ⟨p,⟨q,hq⟩,hp⟩ := exists_idempotent_in_compact_subsemigroup
    Ultrafilter.continuous_mul_left J ⟨u*u,u,rfl⟩ hc hmul
  let K := fun s : Node => p.map fun t => s ++ t
  refine ⟨K,?_,?_,?_⟩
  · intro s P
    have he := Ultrafilter.eventually_mul p p (fun t => P (s ++ t))
    rw [hp] at he
    change (∀ᶠ a in p, ∀ᶠ b in p, P ((s ++ a) ++ b)) ↔ ∀ᶠ a in p, P (s ++ a)
    simpa only [show ∀ a b : Node, a*b = a ++ b from fun _ _ => rfl,
      List.append_assoc] using he.symm
  · intro s P h
    change ∀ᶠ a in p, P (s ++ a) at h
    rw [← hq,Ultrafilter.eventually_mul] at h
    obtain ⟨a,ha⟩ := h.exists
    refine ⟨s ++ a,List.prefix_append _ _,?_⟩
    exact (ev_map.mp ha).mono fun i hi => by rw [List.append_assoc]; exact hi
  · intro s
    exact ev_map.mpr (Eventually.of_forall fun t => List.prefix_append s t)

end

/-- Along every finite walk the sampled nodes lie on the branch ending
at the final node. -/
theorem Motion.above (D : Motion) (n : ℕ) (s : Node) :
    ∀ᶠ p in (walk D.K n s).toFilter, s <+: p.2 ∧ ∀ t ∈ p.1, t <+: p.2 := by
  induction n generalizing s with
  | zero => exact walk_zero.mpr ⟨List.prefix_refl _,by simp⟩
  | succ n ih =>
    refine walk_succ.mpr ((D.extends_node s).mono fun t ht =>
      (ih t).mono fun p hp => ⟨ht.trans hp.1,?_⟩)
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact hp.1
    · exact hp.2 _ hu

end
end SimplicityViaCuts.Tree
