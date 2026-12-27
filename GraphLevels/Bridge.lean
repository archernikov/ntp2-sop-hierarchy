module
public import GraphLevels.Width

/-! # Keeping both ends fixed while moving the middle of each path -/
@[expose] public section
noncomputable section
namespace OrderLaws.GraphLevels
open Diagram Atom
open scoped Classical
variable {D E : Diagram} {B C V Z : Set ℕ} {x n : ℕ} {μ : Law World}

theorem trace_edge {S : Set ℕ} {p : Perm} (h : E.Trace (D.pull p) S 0)
    {u v : ℕ} (hu : u ∈ S) (hv : v ∈ S) (edge : E.R u v) : D.R (p u) (p v) := by
  have g := (h.1 (atPair u v) edge_valid rfl
    (by rw [pair_span]; exact Set.insert_subset hu (Set.singleton_subset_iff.mpr hv))).mp edge
  have eq : (atPair u v).go p = atPair (p u) (p v) := by
    unfold atPair go
    congr 1
    ext i
    simp only [Function.comp_apply]
    split <;> rfl
  change D.yes ((atPair u v).go p) at g
  rwa [eq] at g

/-- The threshold is used only for the new mixed signs in a request. -/
def allow (μ : Law World) (n : ℕ) (a : Atom) := μ.ev a.pay ≤ funds n / 2

theorem allow_cost (μ : Law World) (n : ℕ) (a : Atom) :
    μ.ev (signCost (allow μ n a) a) ≤ funds n / 2 := by
  by_cases yes : allow μ n a
  · have eq : signCost (allow μ n a) a = a.pay := by ext o; simp [signCost,yes]
    rw [eq]
    exact yes
  have eq : signCost (allow μ n a) a = fun o => -a.pay o := by ext o; simp [signCost,yes]
  rw [eq,Law.ev_neg]
  unfold allow at yes
  linarith [funds_pos n]

theorem bridge (hd : D.Rich) (hn : 0 < n) (hf : (B ∪ C).Finite)
    (hc : (B ∪ C).ncard ≤ n) (free : ∀ i ≤ n, D.FreeAt i B (B ∪ C))
    (hμ : D.Legal (B ∪ C) μ) (xb : x ∈ B) (xc : x ∈ C)
    (vc : V ⊆ C) (vb : ∀ v ∈ V, v ∉ B)
    (zb : Z ⊆ B) (zc : ∀ z ∈ Z, z ∉ C)
    (initial : ∀ v ∈ V, D.R x v)
    (cheap : ∀ v ∈ V, ∀ z ∈ Z, μ.ev (atPair v z).pay ≤ funds n / 2) :
    ∃ p : Perm, ∀ v ∈ V, D.R x (p v) ∧ ∀ z ∈ Z, D.R (p v) z := by
  let E := D.patch B C n μ (allow μ n)
  obtain ⟨p,hp,ht⟩ := hd.reassign hf hc free
    ((hμ.restrict Set.subset_union_left).partial n)
    ((hμ.restrict Set.subset_union_right).partial n) (q := allow μ n)
    (fun a _ _ => allow_cost μ n a)
  refine ⟨p,?_⟩
  intro v hv
  have hx : E.R x v := by
    have nm : ¬ Mixed (atPair x v) B C := fun h => h.2 (by
      rw [pair_span]
      exact Set.insert_subset xc (Set.singleton_subset_iff.mpr (vc hv)))
    change (D.patch B C n μ (allow μ n)).yes (atPair x v)
    rw [D.patch_eq _ _ _ _ _ (show (atPair x v).rank < n from hn),ite_eq_right nm]
    exact initial v hv
  have left := trace_edge (ht 0 hn) (Or.inl xb) (Or.inr (vc hv)) hx
  rw [hp x xb] at left
  refine ⟨left,?_⟩
  intro z hz
  have he : E.R v z := by
    have mx : Mixed (atPair v z) B C := by
      unfold Mixed
      rw [pair_span]
      exact ⟨fun h => vb v hv (h (by simp)),fun h => zc z hz (h (by simp))⟩
    change (D.patch B C n μ (allow μ n)).yes (atPair v z)
    rw [D.patch_eq _ _ _ _ _ (show (atPair v z).rank < n from hn),ite_eq_left mx]
    exact cheap v hv z hz
  have right := trace_edge (ht 0 hn) (Or.inr (vc hv)) (Or.inl (zb hz)) he
  rwa [hp z (zb hz)] at right

end OrderLaws.GraphLevels
end
end
