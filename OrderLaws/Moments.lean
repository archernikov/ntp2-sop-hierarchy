module
public import OrderLaws.Law
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # An exponential moment bound for counting sign patterns -/
@[expose] public section
noncomputable section
namespace OrderLaws
open Finset Real
open scoped Classical

namespace Law
variable {Ω I : Type} [Fintype I] (μ : Law Ω)

theorem ev_add (f g : Ω → ℝ) :
    μ.ev (fun o => f o + g o) = μ.ev f + μ.ev g := map_add μ.ev f g

theorem ev_mul (t : ℝ) (f : Ω → ℝ) :
    μ.ev (fun o => t * f o) = t * μ.ev f := map_smul μ.ev t f

theorem ev_sum (f : I → Ω → ℝ) :
    μ.ev (fun o => ∑ i, f i o) = ∑ i, μ.ev (f i) := by
  rw [← map_sum]
  congr 1
  ext
  simp [Finset.sum_apply]

theorem ev_exp (f : Ω → ℝ) : exp (μ.ev f) ≤ μ.ev (fun o => exp (f o)) := by
  let t := μ.ev f
  have h (o : Ω) : exp t * (f o - t + 1) ≤ exp (f o) := by
    have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (f o - t)) (Real.exp_pos t).le
    rwa [← Real.exp_add,add_sub_cancel] at b
  have he := μ.mono (show (fun o => exp t * (f o - t + 1)) ≤ fun o => exp (f o) from h)
  rw [μ.ev_mul,μ.ev_add _ (fun _ => 1),μ.ev_shift,μ.const,show μ.ev f - t = 0 by exact sub_self _,
    zero_add,mul_one] at he
  exact he

end Law

namespace Signs
abbrev Choices (r : ℕ) := Fin r → Bool

def spin (b : Bool) (x : ℝ) := if b then x else -x

def weight {r : ℕ} (t : ℝ) (x : Fin r → ℝ) (s : Choices r) :=
  exp (∑ i, t * spin (s i) (x i))

variable {r : ℕ} {t : ℝ}

theorem one {x : ℝ} (hx : |x| ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∑ b : Bool, exp (t * spin b x) ≤ 2 * exp (t^2) := by
  rw [Fintype.sum_bool]
  have h : |t*x| ≤ t := by
    rw [abs_mul,abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left hx ht).trans_eq (mul_one _)
  have h' : |t * -x| ≤ t := by rwa [mul_neg,abs_neg]
  have left := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h.trans ht'))).2
  have right := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h'.trans ht'))).2
  have sq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at sq
  change exp (t*x) + exp (t * -x) ≤ _
  linarith [Real.add_one_le_exp (t^2)]

theorem many {x : Fin r → ℝ} (hx : ∀ i, |x i| ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∑ s : Choices r, weight t x s ≤ (2 * exp (t^2))^r := by
  let f (i : Fin r) (b : Bool) := exp (t * spin b (x i))
  have e : ∑ s : Choices r, weight t x s = ∏ i, ∑ b, f i b := by
    rw [Fintype.prod_sum (κ := fun _ => Bool)]
    exact sum_congr rfl fun s _ => Real.exp_sum _ _
  rw [e]
  have h : (∏ i, ∑ b, f i b) ≤ ∏ _ : Fin r, 2 * exp (t^2) :=
    prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
      (fun i _ => one (hx i) ht ht')
  simpa using h

theorem upper {V : Choices r → Fin r → ℝ} (hv : ∀ s i, |V s i| ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∑ s, weight t (V s) s ≤ (Set.range V).ncard * (2 * exp (t^2))^r := by
  let P := (Set.finite_range V).toFinset
  have mem (s) : V s ∈ P := (Set.finite_range V).mem_toFinset.mpr ⟨s,rfl⟩
  calc
    _ ≤ ∑ s, ∑ v ∈ P, weight t v s := sum_le_sum fun s _ =>
      single_le_sum (fun _ _ => (Real.exp_pos _).le) (mem s)
    _ = ∑ v ∈ P, ∑ s, weight t v s := sum_comm
    _ ≤ ∑ _ ∈ P, (2 * exp (t^2))^r := by
      apply sum_le_sum
      intro v h
      obtain ⟨s,rfl⟩ := (Set.finite_range V).mem_toFinset.mp h
      exact many (hv s) ht ht'
    _ = _ := by rw [sum_const,nsmul_eq_mul,Set.ncard_eq_toFinset_card _ (Set.finite_range V)]

end Signs
end OrderLaws
end
end
