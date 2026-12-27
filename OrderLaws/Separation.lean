module
public import OrderLaws.Moments

/-!
# Uniform separation requires exponentially many sampled vectors

For each choice of signs there is a vector of random variables with
the corresponding expectations, separated by a fixed positive margin
from zero. Their pointwise ranges must grow faster than any polynomial.
-/
@[expose] public section
noncomputable section
namespace OrderLaws.Signs
open Finset Real Filter
open scoped Classical

variable {r : ℕ} {Ω : Type} {α t : ℝ}

theorem lower (μ : Law Ω) (s : Choices r) {f : Ω → Fin r → ℝ}
    (h : ∀ i, α ≤ spin (s i) (μ.ev (fun o => f o i))) (ht : 0 ≤ t) :
    exp (t*α)^r ≤ μ.ev (fun o => weight t (f o) s) := by
  let g (i) (o) := t * spin (s i) (f o i)
  have b (i) : t*α ≤ μ.ev (g i) := by
    unfold g
    rw [μ.ev_mul]
    apply mul_le_mul_of_nonneg_left _ ht
    have e : μ.ev (fun o => spin (s i) (f o i)) =
        spin (s i) (μ.ev (fun o => f o i)) := by
      cases hsi : s i <;> simp [spin,Law.ev_neg]
    rw [e]
    exact h _
  have hm : (r:ℝ) * (t*α) ≤ μ.ev (fun o => ∑ i, g i o) := by
    rw [μ.ev_sum g]
    simpa using (sum_le_sum (s := univ) (fun i _ => b i))
  rw [← Real.exp_nat_mul]
  exact (Real.exp_monotone hm).trans (μ.ev_exp _)

theorem count (μ : Law Ω) (V : Ω → Choices r → Fin r → ℝ)
    (bounded : ∀ o s i, |V o s i| ≤ 1)
    (separated : ∀ s i, α ≤ spin (s i) (μ.ev (fun o => V o s i)))
    (ht : 0 ≤ t) (ht' : t ≤ 1) {K : ℕ} (size : ∀ o, (Set.range (V o)).ncard ≤ K) :
    exp (t*α-t^2)^r ≤ K := by
  let w (s) (o) := weight t (V o s) s
  have h₁ : (2:ℝ)^r * exp (t*α)^r ≤ μ.ev (fun o => ∑ s, w s o) := by
    rw [μ.ev_sum w]
    have h : ∑ _ : Choices r, exp (t*α)^r ≤ ∑ s, μ.ev (w s) :=
      sum_le_sum (fun s _ => lower μ s (f := fun o => V o s) (separated s) ht)
    simpa [Choices,Fintype.card_fun] using h
  have h₂ : μ.ev (fun o => ∑ s, w s o) ≤ (K : ℝ) * (2 * exp (t^2))^r := by
    apply μ.le_of_forall
    intro o
    exact (upper (bounded o) ht ht').trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size o)) (by positivity))
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (2 * exp (t^2))^r by positivity)
  calc
    exp (t*α-t^2)^r * (2 * exp (t^2))^r = (2:ℝ)^r * exp (t*α)^r := by
      rw [← mul_pow,← mul_pow, mul_left_comm,← Real.exp_add,sub_add_cancel]
    _ ≤ _ := h₁.trans h₂

theorem beats_poly (b : ℝ) (hb : 1 < b) (C d : ℕ) :
    ∃ r : ℕ, 0 < r ∧ ((C * r^d : ℕ) : ℝ) < b^r := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d hb
  have hm := h.const_mul (C : ℝ)
  rw [mul_zero] at hm
  have hp := hm.eventually_lt_const (show (0:ℝ) < 1 by norm_num)
  obtain ⟨r,hr,hlt⟩ := ((eventually_gt_atTop 0).and hp).exists
  refine ⟨r,hr,?_⟩
  rw [Nat.cast_mul,Nat.cast_pow]
  rw [← mul_div_assoc,div_lt_iff₀ (pow_pos (lt_trans zero_lt_one hb) r),one_mul] at hlt
  exact hlt

theorem impossible (α : ℝ) (ha : 0 < α) (ha' : α ≤ 1) (C d : ℕ) :
    ∃ r : ℕ, 0 < r ∧ ∀ (μ : Law Ω) (V : Ω → Choices r → Fin r → ℝ),
      (∀ o s i, |V o s i| ≤ 1) →
      (∀ s i, α ≤ spin (s i) (μ.ev (fun o => V o s i))) →
      (∀ o, (Set.range (V o)).ncard ≤ C * r^d) → False := by
  let t := α/2
  have h : 1 < exp (t*α-t^2) := by
    rw [one_lt_exp_iff]
    unfold t
    nlinarith [mul_pos ha ha]
  obtain ⟨r,hr,large⟩ := beats_poly _ h C d
  refine ⟨r,hr,?_⟩
  intro μ V bd sep small
  exact (not_le_of_gt large) (count μ V bd sep (show 0 ≤ t by unfold t; linarith)
    (by unfold t; linarith) small)

end OrderLaws.Signs
end
end
