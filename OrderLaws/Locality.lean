module

public import OrderLaws.Orders
public import OrderLaws.Tests

/-! # The test payoffs depend only on the retained part of their support. -/

@[expose] public section
noncomputable section
namespace OrderLaws

variable {V I Ω : Type}

namespace View
variable (F : View V Ω)

theorem envelope_restrict (p : F.Pastes)
    {f : Ω → ℝ} (hf : SmallRange f) {A U : Set V} (hU : F.Local U f) :
    F.envelope A hf = F.envelope (A ∩ U) hf := by
  ext x
  let y := F.opt (A ∩ U) hf x
  have h : F.same (A ∩ U) x y := (F.eqv _).symm (F.opt_same _ hf x)
  obtain ⟨z,hz,hzy⟩ := p A U x y h
  apply le_antisymm
  · exact (F.opt_le A hf x z hz).trans_eq (hU hzy)
  · exact F.opt_le _ hf x _ (F.mono Set.inter_subset_left (F.opt_same A hf x))

end View

namespace Costs
variable (c : Costs V I Ω)

theorem aggregate_local (L : Finset I) (w : ↥L → ℝ) :
    c.view.Local (c.frame.vertices L)
      (fun x => avg w (fun i : ↥L => c.d i x)) := by
  intro x y hxy
  unfold avg
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun a => w i * a) (c.loc i (c.view.mono (c.frame.supp_sub i.2) hxy))

theorem H_restrict (p : c.view.Pastes) (L : Finset I) (A : Set V) (w : ↥L → ℝ) :
    c.H L A w = c.H L (A ∩ c.frame.vertices L) w :=
  c.view.envelope_restrict p _ (c.aggregate_local L w)

theorem test_restrict (p : c.view.Pastes) (s : Step) (L : Finset I)
    (A : Set V) (w : ↥L → ℝ) :
    c.test s L A w = c.test s L (A ∩ c.frame.vertices L) w := by
  unfold test
  rw [c.H_restrict p L A w]

theorem ordinary_order_test (c : Costs V I (Arrangement V))
    (h : c.view = Arrangement.view V) (s : Step) (L : Finset I)
    (A : Set V) (w : ↥L → ℝ) :
    (Arrangement.view V).Local (A ∩ c.frame.vertices L) (c.test s L A w) := by
  have p : c.view.Pastes := by rw [h]; exact Arrangement.pastes _
  rw [c.test_restrict p s L A w, ← h]
  exact c.test_local s L _ w

end Costs
end OrderLaws
end
end
