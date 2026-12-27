module
public import OrderLaws.Partial

/-! # Realizing small mixed costs while keeping the parameters fixed -/
@[expose] public section
noncomputable section
namespace OrderLaws.Diagram
open scoped Classical
variable {D E : Diagram} {S A B C : Set ℕ} {n i : ℕ} {μ ν : Law World}

theorem Rich.reassign (hd : D.Rich) (hf : (B ∪ C).Finite) (hb : (B ∪ C).ncard ≤ n)
    (free : ∀ i ≤ n, D.FreeAt i B (B ∪ C)) (left : D.Partial B n μ)
    (right : D.Partial C n μ)
    {q : Atom → Prop}
    (cost : ∀ a ∈ pool (B ∪ C) n, Mixed a B C → μ.ev (signCost (q a) a) ≤ funds n / 2) :
    ∃ p : Perm, Fixes p B ∧ ∀ i < n,
      (D.patch B C n μ q).Trace (D.pull p) (B ∪ C) i := by
  have req : (D.patch B C n μ q).Request (B ∪ C) B n :=
    ⟨hf,hb,Set.subset_union_left,patch_rules
      (fun i _ => (hd.1 _ hf).rule i) left right free cost,free⟩
  exact hd.2 _ _ _ _ req (fun i _ => (D.patch_alike n μ q (Or.inl Set.Subset.rfl) i).symm)

theorem eval_of_trace (h : ∀ i < n, D.Trace E S i)
    (sub : D.ball n n A ⊆ S) : D.Near E n A :=
  near_of_trace (fun i hi => (h i hi).restrict sub)

theorem patch_eval (D : Diagram) (B C n μ q x w) :
    (D.patch B C n μ q).eval x w = D.eval x w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [eval_cons,eval_cons,ih]; rfl

theorem patch_ball (D : Diagram) (B C n μ q k m A) :
    (D.patch B C n μ q).ball k m A = D.ball k m A := by
  simp only [ball,patch_eval]

theorem near_patch (D : Diagram) (B C n μ q) {k : ℕ} (hk : k ≤ n)
    (sub : D.ball k k A ⊆ B ∪ C) (p : Perm)
    (tr : ∀ i < n, (D.patch B C n μ q).Trace (D.pull p) (B ∪ C) i) :
    (D.patch B C n μ q).Near (D.pull p) k A := by
  apply eval_of_trace (fun i hi => tr i (hi.trans_le hk))
  rw [patch_ball]
  exact sub

end OrderLaws.Diagram
end
end
