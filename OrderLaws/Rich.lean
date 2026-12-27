module
public import OrderLaws.Trace

/-!
# The richness condition

Each finite viable template can be realized up to a given level over
parameters whose traces match one level further.
-/
@[expose] public section
noncomputable section
namespace OrderLaws.Diagram
open scoped Classical

def Rich (D : Diagram) :=
  (∀ S : Set ℕ, S.Finite → D.Viable S) ∧
  ∀ (Q : Diagram) (C A : Set ℕ) (n : ℕ), Q.Request C A n →
    (∀ i ≤ n, Q.Alike D A i) →
    ∃ p : Perm, Fixes p A ∧ ∀ i < n, Q.Trace (D.pull p) C i

variable {D E Q : Diagram} {A B C : Set ℕ}

@[simp] theorem symm_pull (D : Diagram) (p : Perm) : (D.pull p.symm).pull p = D :=
  D.pull_symm p.symm

theorem Rich.pull (p : Perm) (h : D.Rich) : (D.pull p).Rich := by
  constructor
  · intro S hs
    exact Viable.pull p (h.1 _ (hs.image p))
  · intro Q C A n req agree
    have req' := req.pull p.symm
    have eq (i) (hi : i ≤ n) : (Q.pull p.symm).Alike D (p '' A) i := by
      have e : Q.Alike (D.pull p) (p.symm '' (p '' A)) i := by
        rw [p.symm_image_image]
        exact agree i hi
      simpa using e.pull p.symm
    obtain ⟨q,f,eye⟩ := h.2 _ _ _ _ req' eq
    refine ⟨(p.trans q).trans p.symm,?_,?_⟩
    · intro x hx
      change p.symm (q (p x)) = _
      rw [f (p x) (Set.mem_image_of_mem _ hx),p.symm_apply_apply]
    · intro i hi
      have hh := (eye i hi).pull p
      rw [symm_pull] at hh
      have he : ((p.trans q).trans p.symm).trans p = p.trans q := by
        ext; simp
      rw [pull_trans,he]
      exact hh

theorem alike_empty (D E : Diagram) (n : ℕ) : D.Alike E ∅ n := by
  have ht (F G : Diagram) : F.Trace G ∅ n := by
    refine ⟨?_,fun _ _ hx => hx.elim⟩
    intro a hv _ hs
    obtain ⟨x,hx⟩ := Atom.supported hv
    exact (hs hx).elim
  exact ⟨ht D E,ht E D⟩

end OrderLaws.Diagram
end
end
