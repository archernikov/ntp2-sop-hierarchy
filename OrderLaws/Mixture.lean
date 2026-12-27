module
public import OrderLaws.Margins

/-! # Estimates for the two successive convex combinations -/
@[expose] public section
noncomputable section
namespace OrderLaws

theorem mix_bound {x y a b t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : x ≤ a) (hy : y ≤ b) :
    (1-t) * x + t * y ≤ (1-t) * a + t * b :=
  add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht'))
    (mul_le_mul_of_nonneg_left hy ht)

theorem mix_rise {x y t : ℝ} (ht : 0 ≤ t) (hy : y ≤ x + 1) :
    (1-t) * x + t * y ≤ x + t := by
  linarith [mul_le_mul_of_nonneg_left hy ht]

theorem two_mixtures {x y z p δ : ℝ} (hp : 0 < p) (hδ : p ≤ δ) (sm : δ ≤ 1/100)
    (hy : y ≤ x + 1) (hz : z ≤ ((1-p/4) * x + (p/4) * y) + 1)
    (hx : x ≤ δ)
    (cases : (y = x ∧ z ≤ δ-p/2) ∨ y ≤ δ-p/2 ∨ x ≤ δ/2) :
    (1-p^2/16) * ((1-p/4) * x + (p/4) * y) + (p^2/16) * z ≤ δ - p^4 := by
  have p₂ : p^2 ≤ p / 100 := by nlinarith
  have p₃ : p^3 ≤ p^2 / 100 := by
    linarith [mul_le_mul_of_nonneg_right p₂ hp.le]
  have p₄ : p^4 ≤ p^3 / 100 := by
    linarith [mul_le_mul_of_nonneg_right p₃ hp.le]
  have pos : 0 ≤ p^2/16 := by positivity
  rcases cases with ⟨rfl,left⟩|right|light
  · have b := mix_bound pos (by linarith) hx left
    linarith [pow_pos hp 3]
  · have b := mix_bound (t := p/4) (by linarith) (by linarith) hx right
    linarith [mix_rise pos hz]
  · linarith [mix_rise pos hz, mix_rise (show (0:ℝ) ≤ p/4 by positivity) hy]

end OrderLaws
end
end
