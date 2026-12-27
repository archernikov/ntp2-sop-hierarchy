module
public import OrderLaws.Permutation
public import Mathlib.Data.Set.Finite.Lattice

/-! # Partial traces under change of coordinates -/
@[expose] public section
noncomputable section
namespace OrderLaws
open scoped Classical

def Fixes (p : Perm) (S : Set ℕ) := ∀ x ∈ S, p x = x

namespace Fixes
variable {p : Perm} {A C : Set ℕ}

theorem inv (h : Fixes p A) : Fixes p.symm A := fun x hx => p.symm_apply_eq.mpr (h x hx).symm

theorem image (h : Fixes p A) : p '' A = A :=
  (Set.image_congr (g := id) h).trans (Set.image_id A)

theorem sub (h : Fixes p A) (hs : C ⊆ A) : Fixes p C := fun x hx => h x (hs hx)

end Fixes

/-- Reserve all sufficiently large odd numbers for future steps. -/
def Room (B : Set ℕ) := ∃ k : ℕ, ∀ i ≥ k, 2*i+1 ∉ B

theorem Room.add {B C : Set ℕ} (h : Room B) (hf : C.Finite) : Room (B ∪ C) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨m,hm⟩ := hf.bddAbove
  refine ⟨k+m+1,?_⟩
  rintro i hi (hb|hc)
  · exact hk i (by omega) hb
  · have := hm hc
    omega

/-- Move the non-base part of a finite set away from the current stage. -/
theorem fresh_copy {A B C : Set ℕ} (hf : C.Finite) (hb : Room B) (hac : A ⊆ C)
    (hab : A ⊆ B) : ∃ p : Perm, Fixes p A ∧ B ∩ p '' C = A := by
  obtain ⟨k,hk⟩ := hb
  let g (x : ↥C) := if x.val ∈ A then x.val else 2*(k+x.val)+1
  have big (x : ↥C) (hx : x.val ∉ A) : g x ∉ B := by
    simp only [g,ite_eq_right hx]; exact hk _ (by omega)
  have small (x : ↥C) (hx : x.val ∈ A) : g x ∈ B := by
    simp only [g,ite_eq_left hx]; exact hab hx
  have inj : Function.Injective g := by
    intro x y e
    by_cases ax : x.val ∈ A <;> by_cases ay : y.val ∈ A
    · exact Subtype.ext (by simpa [g,ax,ay] using e)
    · exact (big y ay (e ▸ small x ax)).elim
    · exact (big x ax (e.symm ▸ small y ay)).elim
    · exact Subtype.ext (by simpa [g,ax,ay] using e)
  let := hf.fintype
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair Subtype.val g Subtype.val_injective inj
  have fix : Fixes p A := by
    intro x hx
    exact (hp ⟨x,hac hx⟩).trans (ite_eq_left hx)
  refine ⟨p,fix,Set.Subset.antisymm ?_ (fun x hx => ⟨hab hx,x,hac hx,fix x hx⟩)⟩
  rintro _ ⟨hy,x,hx,rfl⟩
  by_cases h : x ∈ A
  · exact (fix x h).symm ▸ h
  · apply (big ⟨x,hx⟩ h _).elim
    rw [← hp]
    exact hy

namespace Diagram
variable {D E F : Diagram} {S A C : Set ℕ} {p : Perm} {i : ℕ}

theorem Trace.trans (h : D.Trace E S i) (k : E.Trace F S i) : D.Trace F S i := by
  refine ⟨fun a ha hr hs => (h.1 a ha hr hs).trans (k.1 a ha hr hs),?_⟩
  intro j x hx hs
  have e := h.2 j x hx hs
  exact (k.2 j x hx (e.symm ▸ hs)).trans e

theorem Trace.restrict (h : D.Trace E S i) (hs : A ⊆ S) : D.Trace E A i :=
  ⟨fun a ha hr h' => h.1 a ha hr (h'.trans hs),fun j x hx hy => h.2 j x (hs hx) (hs hy)⟩

theorem Trace.refl (D : Diagram) (S : Set ℕ) (i : ℕ) : D.Trace D S i :=
  ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ => rfl⟩

theorem Alike.refl (D : Diagram) (S : Set ℕ) (i : ℕ) : D.Alike D S i :=
  ⟨Trace.refl .., Trace.refl ..⟩

theorem Alike.symm (h : D.Alike E S i) : E.Alike D S i := And.symm h
theorem Alike.trans (h : D.Alike E S i) (k : E.Alike F S i) : D.Alike F S i :=
  ⟨h.1.trans k.1,k.2.trans h.2⟩

theorem Alike.restrict (h : D.Alike E S i) (hs : A ⊆ S) : D.Alike E A i :=
  ⟨h.1.restrict hs,h.2.restrict hs⟩

theorem Trace.pull (p : Perm) (h : D.Trace E (p '' S) i) :
    (D.pull p).Trace (E.pull p) S i := by
  constructor
  · intro a hv hr hs
    exact h.1 (a.go p) hv hr (by rw [Atom.go_span]; exact Set.image_mono hs)
  · intro j x hx hy
    apply p.injective
    rw [pull_f,pull_f]
    exact h.2 j (p x) (Set.mem_image_of_mem _ hx) ⟨_,hy,D.pull_f p i j x⟩

theorem Alike.pull (p : Perm) (h : D.Alike E (p '' S) i) :
    (D.pull p).Alike (E.pull p) S i :=
  ⟨h.1.pull p,h.2.pull p⟩

theorem alike_fixed (D : Diagram) (hp : Fixes p S) (i : ℕ) : D.Alike (D.pull p) S i := by
  have one (E : Diagram) (q : Perm) (hq : Fixes q S) : E.Trace (E.pull q) S i := by
    constructor
    · intro a _ _ hs
      change E.yes a ↔ E.yes (a.go q)
      rw [Atom.go_fixed hq hs]
    · intro j x hx hy
      apply q.injective
      rw [pull_f,hq x hx,hq _ hy]
  exact ⟨one _ p hp,by simpa using one (D.pull p) p.symm hp.inv⟩

end Diagram
end OrderLaws
end
end
