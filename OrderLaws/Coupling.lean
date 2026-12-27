module
public import OrderLaws.Orders
public import Mathlib.Algebra.BigOperators.Pi

/-!
# Conditional probability on a finite partition

Here a law is a positive unital functional on all functions, so that
conditioning and integration can be defined without a measurable space.
-/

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

def cond (k : K) (x : Ω) : Law Ω :=
  if h : μ.mass q k = 0 then pure x else
  { ev := (μ.mass q k)⁻¹ • μ.part q k
    mono := fun _ _ e => mul_le_mul_of_nonneg_left (μ.part_mono q k e)
      (inv_nonneg.mpr (μ.mass_nonneg q k))
    const := by
      intro a
      simp only [LinearMap.smul_apply, smul_eq_mul, part_const]
      rw [mul_comm a, ← mul_assoc, inv_mul_cancel₀ h, one_mul] }

theorem cond_congr {k : K} {x : Ω} (hx : q x = k) {f g : Ω → ℝ}
    (h : ∀ y, q y = k → f y = g y) :
    (μ.cond q k x).ev f = (μ.cond q k x).ev g := by
  unfold cond
  split
  · exact h _ hx
  · simp only [LinearMap.smul_apply, μ.part_congr q h]

theorem weighted_cond (k : K) (x : Ω) (f : Ω → ℝ) :
    μ.mass q k * (μ.cond q k x).ev f = μ.part q k f := by
  unfold cond
  split
  next h => rw [h, zero_mul, zero_mass _ (μ.part_mono q k) h f]
  next h =>
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]

def bind (F : Ω → Law Ω) : Law Ω where
  ev :=
    { toFun := fun f => μ.ev fun x => (F x).ev f
      map_add' := by
        intro f g
        rw [← map_add]
        congr 1
        ext x
        simp
      map_smul' := by
        intro t f
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        ext x
        simp }
  mono := fun _ _ h => μ.mono (fun x => (F x).mono h)
  const a := by
    change μ.ev (fun x => (F x).ev (fun _ => a)) = _
    simp only [Law.const]

theorem bind_ev (F : Ω → Law Ω) (f : Ω → ℝ) :
    (μ.bind F).ev f = μ.ev (fun x => (F x).ev f) := rfl

variable (ν : Law Ω) (join : Ω → Ω → Ω)

def transport : Law Ω :=
  μ.bind fun x => (ν.cond q (q x) x).map (join x)

theorem transport_left (f : Ω → ℝ)
    (h : ∀ x y, q x = q y → f (join x y) = f x) :
    (μ.transport q ν join).ev f = μ.ev f := by
  rw [transport, bind_ev]
  congr 1
  ext x
  rw [map_ev, ν.cond_congr q (x := x) rfl (g := fun _ => f x)
    (fun y hy => h x y hy.symm), Law.const]

theorem transport_right [Fintype K] {ε : ℝ}
    (hm : ∀ k, |μ.mass q k - ν.mass q k| ≤ ε)
    (f : Ω → ℝ) (hf : ∀ x, |f x| ≤ 1)
    (h : ∀ x y, q x = q y → f (join x y) = f y) :
    (μ.transport q ν join).ev f ≤ ν.ev f + Fintype.card K * ε := by
  let g (x : Ω) := (ν.cond q (q x) x).ev f
  have e : (μ.transport q ν join).ev f = μ.ev g := by
    rw [transport, bind_ev]
    congr 1
    ext x
    exact ν.cond_congr q (x := x) rfl (f := fun y => f (join x y))
      (fun y hy => h x y hy.symm)
  rw [e, ← μ.parts q, ← ν.parts q, ← card_univ, ← nsmul_eq_mul, ← sum_const,
    ← sum_add_distrib]
  apply sum_le_sum
  intro k _
  by_cases hz : ν.mass q k = 0
  · have bg : μ.part q k g ≤ μ.part q k (fun _ => 1) :=
      μ.part_mono q k (fun x => (abs_le.mp ((ν.cond q (q x) x).abs_ev_le hf)).2)
    have eq := zero_mass _ (ν.part_mono q k) hz f
    have l := (abs_le.mp (hm k)).2
    rw [hz,sub_zero] at l
    rw [eq,zero_add]
    exact bg.trans l
  · let c := (ν.mass q k)⁻¹ * ν.part q k f
    have eq : μ.part q k g = c * μ.mass q k := by
      rw [← μ.part_const]
      apply μ.part_congr
      intro x hx
      unfold g
      rw [hx,cond,dite_eq_right hz]
      rfl
    have pos := lt_of_le_of_ne (ν.mass_nonneg q k) (Ne.symm hz)
    have b : |c| ≤ 1 := by
      have up := ν.part_mono q k (show f ≤ fun _ => 1 from fun x => (abs_le.mp (hf x)).2)
      have lo := ν.part_mono q k (show (fun _ => -1) ≤ f from fun x => (abs_le.mp (hf x)).1)
      rw [part_const] at up lo
      rw [show c = ν.part q k f / ν.mass q k by rw [div_eq_inv_mul],abs_le]
      exact ⟨(le_div_iff₀ pos).mpr lo,(div_le_iff₀ pos).mpr up⟩
    have l : |c * (μ.mass q k - ν.mass q k)| ≤ ε := by
      rw [abs_mul]
      exact (mul_le_mul b (hm k) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have eq' : c * ν.mass q k = ν.part q k f := by
      unfold c
      rw [mul_right_comm, inv_mul_cancel₀ hz, one_mul]
    rw [eq, ← eq']
    linarith [(abs_le.mp l).2]

end Law
end OrderLaws
end
end
