module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# Numerical margins in a projection step

We use one step at a time. The two applications of the mixture estimate
are removal of a small constraint and amalgamation over a retained set.
-/
@[expose] public section
noncomputable section
namespace OrderLaws

def gap (δ : ℝ) : ℕ → ℝ
  | 0 => δ / 2
  | m+1 => gap δ m ^ 2 / 32

variable {δ σ : ℝ}

@[simp] theorem gap_zero : gap δ 0 = δ / 2 := rfl
theorem gap_succ (m : ℕ) : gap δ (m+1) = gap δ m ^ 2 / 32 := rfl

theorem gap_pos (d : 0 < δ) (m : ℕ) : 0 < gap δ m := by
  induction m with
  | zero => rw [gap_zero]; positivity
  | succ m ih => rw [gap_succ]; positivity

theorem gap_le (d : 0 < δ) (u : δ ≤ 1) (m : ℕ) : gap δ m ≤ δ / 2 := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [gap_succ]
    nlinarith [gap_pos d m, mul_le_mul_of_nonneg_left ih (gap_pos d m).le]

theorem gap_anti (d : 0 < δ) (u : δ ≤ 1) : Antitone (gap δ) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [gap_succ]
  have hi := gap_le d u i
  have h := gap_pos d i
  nlinarith [mul_le_mul_of_nonneg_left hi h.le]

theorem gap_small (d : 0 < δ) (u : δ ≤ 1) {m : ℕ} (hm : 0 < m) :
    3 * gap δ m ≤ δ / 4 := by
  have h := gap_anti d u (show 1 ≤ m from hm)
  rw [show 1 = 0 + 1 from rfl, gap_succ, gap_zero] at h
  nlinarith

/-- The common assumptions for a single step. -/
structure Step where
  δ : ℝ
  tail : ℝ
  M : ℕ
  pos : 0 < δ
  small : δ ≤ 1
  tail_nonneg : 0 ≤ tail
  tiny : tail ≤ gap δ M / 100

namespace Step
variable (s : Step)

theorem tail_le : s.tail ≤ s.δ / 200 := by
  linarith [s.tiny, gap_le s.pos s.small s.M]

def weight (m : ℕ) := gap s.δ m / 4

theorem weight_01 (m : ℕ) : 0 ≤ s.weight m ∧ s.weight m ≤ 1 := by
  unfold weight
  constructor
  · exact div_nonneg (gap_pos s.pos m).le (by norm_num)
  · linarith [gap_le s.pos s.small m, s.small]

theorem tail_bound {m : ℕ} (hm : m ≤ s.M) : s.tail ≤ gap s.δ m / 100 := by
  linarith [s.tiny, gap_anti s.pos s.small hm]

theorem improve {m : ℕ} (hm : m+1 ≤ s.M) {a b : ℝ}
    (ha : a ≤ s.δ + s.tail) (hb : b ≤ s.δ - gap s.δ m) :
    (1 - s.weight m) * a + s.weight m * b ≤ s.δ - 3 * gap s.δ (m+1) := by
  obtain ⟨h₁,h₂⟩ := s.weight_01 m
  have h := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h₂))
    (mul_le_mul_of_nonneg_left hb h₁)
  have f : s.weight m * gap s.δ m = 8 * gap s.δ (m+1) := by
    rw [weight, gap_succ]; ring
  linarith [mul_nonneg h₁ s.tail_nonneg, s.tail_bound hm, gap_pos s.pos (m+1)]

theorem stay {m : ℕ} {a b : ℝ} (hba : b ≤ a + 2)
    (ha : a ≤ s.δ - gap s.δ m) :
    (1 - s.weight m) * a + s.weight m * b ≤ s.δ - 3 * gap s.δ (m+1) := by
  have h := mul_le_mul_of_nonneg_left hba (s.weight_01 m).1
  unfold weight at *
  rw [gap_succ]
  have h₁ := gap_pos s.pos m
  have h₂ : gap s.δ m ≤ 1 := by linarith [s.small, gap_le s.pos s.small m]
  linarith [mul_le_mul_of_nonneg_left h₂ h₁.le]

theorem light {m : ℕ} {a b : ℝ} (hba : b ≤ a + 2) (ha : a ≤ s.δ/2) :
    (1 - s.weight m) * a + s.weight m * b ≤ s.δ - 3 * gap s.δ (m+1) := by
  apply s.stay hba
  linarith [gap_le s.pos s.small m]

end Step
end OrderLaws
end
end
