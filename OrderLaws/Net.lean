module
public import OrderLaws.Dual

/-! # Finite nets and the accuracy of the tests -/
@[expose] public section
noncomputable section
namespace OrderLaws
open Finset

variable {I : Type} [Fintype I]

theorem compact_weights : IsCompact (Weights I) := by
  have box : IsCompact {w : I → ℝ | ∀ i, w i ∈ Set.Icc 0 1} :=
    isCompact_pi_infinite (fun i => isCompact_Icc)
  apply box.of_isClosed_subset
  · have eq : Weights I = (⋂ i : I, {w : I → ℝ | 0 ≤ w i}) ∩
        {w : I → ℝ | ∑ i, w i = 1} := by ext; simp [Weights]
    rw [eq]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  intro w hw i
  refine ⟨hw.1 i, ?_⟩
  exact (single_le_sum (s := univ) (fun j _ => hw.1 j) (mem_univ i)).trans_eq hw.2

structure Net (I : Type) [Fintype I] (ε : ℝ) where
  points : Finset (I → ℝ)
  prob : ∀ w ∈ points, w ∈ Weights I
  close : ∀ w ∈ Weights I, ∃ z ∈ points, ∑ i, |w i - z i| ≤ ε

theorem net_exists (I : Type) [Fintype I] {ε : ℝ} (h : 0 < ε) :
    Nonempty (Net I ε) := by
  classical
  let U (w : ↥(Weights I)) := {z : I → ℝ | ∑ i, |z i - w.1 i| < ε}
  have op (w : ↥(Weights I)) : IsOpen (U w) :=
    isOpen_lt (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).sub continuous_const).abs) continuous_const
  have cov : Weights I ⊆ ⋃ w, U w := by
    intro w hw
    apply Set.mem_iUnion.mpr
    exact ⟨⟨w,hw⟩, by simpa [U] using h⟩
  obtain ⟨p,hp⟩ := compact_weights.elim_finite_subcover U op cov
  refine ⟨⟨p.image Subtype.val,?_,?_⟩⟩
  · intro w hw
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hw
    exact z.property
  · intro w hw
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hp hw)
    obtain ⟨hm,he⟩ := Set.mem_iUnion.mp hz
    exact ⟨z.1,mem_image_of_mem _ hm,le_of_lt he⟩

theorem avg_diff_le {w z a : I → ℝ} {C : ℝ} (h : ∀ i, |a i| ≤ C) :
    avg w a - avg z a ≤ (∑ i, |w i - z i|) * C := by
  unfold avg
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [← sub_mul]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _))

namespace Step
variable (s : Step)

def radius := gap s.δ s.M / 16

def net (J : Type) [Fintype J] : Net J s.radius :=
  Classical.choice (net_exists J (div_pos (gap_pos s.pos _) (by norm_num)))

/-- Soundness. Each positive label yields one
attainable vector with a small weighted average. -/
theorem joint {m : ℕ} (hm : m ≤ s.M) (P : Net I s.radius)
    (S : Set (I → ℝ)) (conv : Convex ℝ S) (ne : S.Nonempty)
    (bd : ∀ x ∈ S, ∀ i, |x i| ≤ 2)
    (yes : ∀ z ∈ P.points, ∃ x ∈ S, avg z x ≤ s.δ - 2 * gap s.δ m + 4 * s.tail) :
    ∃ x ∈ S, ∀ i, x i ≤ s.δ - gap s.δ m := by
  suffices goal : ∃ x ∈ S, ∀ i, x i < s.δ - gap s.δ m by
    obtain ⟨x,hx,h⟩ := goal
    exact ⟨x,hx,fun i => (h i).le⟩
  apply strict_minimax S conv ne
  intro w hw
  obtain ⟨z,hz,dist⟩ := P.close w hw
  obtain ⟨x,hx,havg⟩ := yes z hz
  refine ⟨x,hx,?_⟩
  unfold radius at dist
  linarith [avg_diff_le (w := w) (z := z) (bd x hx),
    gap_pos s.pos s.M, gap_anti s.pos s.small hm, s.tiny]

/-- Forcing. One common vector with sufficient
margin excludes any negative test, even at the full tail allowance. -/
theorem force {m : ℕ} (hm : m ≤ s.M) {x : I → ℝ}
    (hx : ∀ i, x i ≤ s.δ - 3 * gap s.δ m) {z : I → ℝ} (hz : z ∈ Weights I) :
    avg z x < s.δ - 2 * gap s.δ m - 4 * s.tail := by
  linarith [avg_le hz hx, s.tail_bound hm, gap_pos s.pos m]

end Step
end OrderLaws
end
end
