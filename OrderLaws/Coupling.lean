module
public import OrderLaws.Orders

/-! # Coupling over a common finite marginal -/
@[expose] public section
noncomputable section
namespace OrderLaws

/-- A positive linear functional of mass zero vanishes. This version
allows an arbitrary outcome space. -/
theorem zero_mass {Ω : Type} (p : (Ω → ℝ) →ₗ[ℝ] ℝ) (hp : Monotone p)
    (hz : p (fun _ => 1) = 0) (f : Ω → ℝ) : p f = 0 := by
  by_contra h
  let g : Ω → ℝ := fun x => (f x)^2
  let a := (p g + 1) / p f
  have hpart : a * p f = p g + 1 := div_mul_cancel₀ _ h
  have he : a • f ≤ g + (a^2) • (fun _ : Ω => (1 : ℝ)) := by
    intro x
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, g]
    nlinarith [sq_nonneg (f x - a)]
  have z := hp he
  rw [map_smul, map_add, map_smul, hz,smul_eq_mul,smul_eq_mul] at z
  linarith

namespace Law
open Finset
variable {Ω K : Type} (μ : Law Ω) (q : Ω → K) [DecidableEq K]

def part (k : K) : (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun f := μ.ev (fun x => if q x = k then f x else 0)
  map_add' f g := by
    rw [← map_add]
    congr 1
    ext x
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' a f := by
    simp only [RingHom.id_apply]
    rw [← map_smul]
    congr 1
    ext x
    simp only [Pi.smul_apply]
    split <;> simp

theorem part_mono (k : K) : Monotone (μ.part q k) := by
  intro f g h
  apply μ.mono
  intro x
  dsimp
  split
  · exact h x
  · exact le_rfl

theorem part_congr {k : K} {f g : Ω → ℝ} (h : ∀ x, q x = k → f x = g x) :
    μ.part q k f = μ.part q k g := by
  change μ.ev (fun x => if q x = k then f x else 0) =
    μ.ev (fun x => if q x = k then g x else 0)
  congr 1
  ext x
  split <;> simp_all

def mass (k : K) := μ.part q k (fun _ => 1)

theorem mass_nonneg (k : K) : 0 ≤ μ.mass q k := by
  unfold mass
  rw [← map_zero (μ.part q k)]
  exact μ.part_mono q k (show (0 : Ω → ℝ) ≤ (fun _ => 1) from fun _ => zero_le_one)

theorem part_const (k : K) (t : ℝ) : μ.part q k (fun _ => t) = t * μ.mass q k := by
  have e : (fun _ : Ω => t) = t • (fun _ => (1:ℝ)) := by ext; simp
  rw [e,map_smul]
  rfl

theorem parts [Fintype K] (f : Ω → ℝ) : ∑ k, μ.part q k f = μ.ev f := by
  change ∑ k, μ.ev (fun x => if q x = k then f x else 0) = _
  rw [← map_sum]
  congr 1
  ext x
  simp [Finset.sum_apply]

theorem mass_cancel (k : K) (f : Ω → ℝ) :
    (μ.mass q k)⁻¹ * (μ.mass q k * μ.part q k f) = μ.part q k f := by
  by_cases hn : μ.mass q k = 0
  · rw [zero_mass (μ.part q k) (μ.part_mono q k) hn f, mul_zero, mul_zero]
  · rw [← mul_assoc, inv_mul_cancel₀ hn,one_mul]

variable (ν : Law Ω) (combine : Ω → Ω → Ω) [Fintype K]

def joined : (Ω → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ k, (μ.mass q k)⁻¹ *
    μ.part q k (fun a => ν.part q k (fun b => f (combine a b)))
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← mul_add, ← map_add]
    congr 2
    ext a
    simp only [Pi.add_apply]
    rw [← map_add]
    rfl
  map_smul' t f := by
    simp only [RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_left_comm]
    congr 1
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext a
    rw [Pi.smul_apply, ← map_smul]
    rfl

theorem joined_mono : Monotone (μ.joined q ν combine) := by
  intro f g h
  apply Finset.sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (μ.mass_nonneg q k))
  apply μ.part_mono q k
  intro a
  apply ν.part_mono q k
  exact fun b => h (combine a b)

theorem joined_left (hm : μ.mass q = ν.mass q) (f : Ω → ℝ)
    (h : ∀ a b, q a = q b → f (combine a b) = f a) :
    μ.joined q ν combine f = μ.ev f := by
  calc
    _ = ∑ k, μ.part q k f := by
      apply Finset.sum_congr rfl
      intro k _
      have eq : μ.part q k (fun a => ν.part q k (fun b => f (combine a b))) =
          μ.mass q k * μ.part q k f := by
        rw [← smul_eq_mul,← map_smul]
        apply μ.part_congr
        intro a ha
        rw [ν.part_congr q (k := k) (g := fun _ => f a)
          (fun b hb => h a b (ha.trans hb.symm)), ν.part_const, hm]
        simp [mul_comm]
      rw [eq,μ.mass_cancel]
    _ = _ := μ.parts q f

theorem joined_right (hm : μ.mass q = ν.mass q) (f : Ω → ℝ)
    (h : ∀ a b, q a = q b → f (combine a b) = f b) :
    μ.joined q ν combine f = ν.ev f := by
  calc
    _ = ∑ k, ν.part q k f := by
      apply Finset.sum_congr rfl
      intro k _
      have eq : μ.part q k (fun a => ν.part q k (fun b => f (combine a b))) =
          μ.mass q k * ν.part q k f := by
        rw [mul_comm, ← μ.part_const]
        apply μ.part_congr
        intro a ha
        exact ν.part_congr q (fun b hb => h a b (ha.trans hb.symm))
      rw [eq,hm,ν.mass_cancel]
    _ = _ := ν.parts q f

def coupling (hm : μ.mass q = ν.mass q) : Law Ω where
  ev := μ.joined q ν combine
  mono := μ.joined_mono q ν combine
  const a := (μ.joined_left q ν combine hm (fun _ => a) (fun _ _ _ => rfl)).trans (μ.const a)

end Law
end OrderLaws
end
end
