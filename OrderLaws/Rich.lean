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

/-- An ordinary diagram with a prescribed interpretation of empty supports. -/
def blank (D : Diagram) (μ : Law World) : Diagram :=
  ⟨fun _ _ x => x,fun a => if a.span ⊆ ∅ then D.yes a else ordinary μ a⟩

theorem blank_empty (D : Diagram) (μ : Law World) (i : ℕ) :
    (D.blank μ).Alike D ∅ i := by
  have hs : (D.blank μ).Signs D ∅ i := fun _ _ _ h => by simp only [blank,ite_eq_left h]
  exact ⟨⟨hs,fun _ _ hx => hx.elim⟩,⟨fun _ hv hr h => (hs _ hv hr h).symm,fun _ _ hx => hx.elim⟩⟩

theorem blank_viable (h : D.Viable ∅) (ν : Law World) (S : Set ℕ) :
    (D.blank ν).Viable S := by
  obtain ⟨μ,h⟩ := h
  let Q := D.blank ν
  have same : Obs.SameLaw ∅ μ ν := by
    intro g hg
    let r : World := ⟨(· < ·),Nat.lt_irrefl,lt_trans,Nat.lt_or_gt_of_ne⟩
    have eq : g = fun _ => g r := funext fun _ => hg (fun _ hx => hx.elim)
    rw [eq,μ.const,ν.const]
  have trivialLaw : Q.Legal ∅ ν := h.copy (fun i => (D.blank_empty ν i).symm.weak) same
  have low (a : Atom) (hs : ¬a.span ⊆ ∅) : ν.ev (Q.cost a) ≤ 0 := by
    have eq : Q.cost a = signCost (ordinary ν a) a := by ext; simp only [Q,blank,cost,signCost,ite_eq_right hs]
    rw [eq]
    exact sign_ordinary _ _
  have hp : Q.Paid S ν := by
    intro a hv _ i
    by_cases hs : a.span ⊆ ∅
    · exact trivialLaw.1 a hv hs i
    · exact Q.paid_of_before ((low a hs).trans (Q.before_nonneg _ 0)) i
  refine ⟨ν,hp,?_⟩
  intro i
  apply Q.check hp
  intro L A _ ne act hl
  obtain ⟨a,ha⟩ := ne
  obtain ⟨x,hx,_⟩ := act.1 a ha
  exact (Q.not_large ((low a (fun h' => (h' hx).elim)).trans (Q.before_nonneg _ i))
    (hl a ha)).elim

end OrderLaws.Diagram
end
end
