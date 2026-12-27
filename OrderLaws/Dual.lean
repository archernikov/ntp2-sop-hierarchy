module

public import OrderLaws.Margins
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Tactic.FieldSimp

/-!
# Finite linear tests

Separation of the attainable vectors from the open lower orthant, followed
by compactness of the weight simplex. Only a strict, one-sided form of
minimax is needed, so the argument also works for non-closed convex sets.
-/

@[expose] public section
noncomputable section
namespace OrderLaws

open Finset

variable {I : Type} [Fintype I]

def Weights (I : Type) [Fintype I] : Set (I → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

def avg (w v : I → ℝ) := ∑ i, w i * v i

theorem avg_const {w : I → ℝ} (h : w ∈ Weights I) (t : ℝ) :
    avg w (fun _ => t) = t := by
  unfold avg
  rw [← Finset.sum_mul, h.2, one_mul]

theorem avg_mono {w a b : I → ℝ} (h : w ∈ Weights I)
    (hab : ∀ i, a i ≤ b i) : avg w a ≤ avg w b :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hab i) (h.1 i)

theorem avg_le {w a : I → ℝ} {t : ℝ} (h : w ∈ Weights I)
    (ht : ∀ i, a i ≤ t) : avg w a ≤ t :=
  (avg_mono (b := fun _ => t) h ht).trans_eq (avg_const h t)

theorem le_avg {w a : I → ℝ} {t : ℝ} (h : w ∈ Weights I)
    (ht : ∀ i, t ≤ a i) : t ≤ avg w a :=
  (avg_const h t).symm.trans_le (avg_mono h ht)

theorem strict_minimax (S : Set (I → ℝ)) (conv : Convex ℝ S)
    (ne : S.Nonempty) (t : ℝ)
    (dual : ∀ w ∈ Weights I, ∃ v ∈ S, avg w v < t) :
    ∃ v ∈ S, ∀ i, v i < t := by
  classical
  by_contra h
  let U : Set (I → ℝ) := {v | ∀ i, v i < t}
  have op : IsOpen U := by
    have eq : U = ⋂ i : I, {v : I → ℝ | v i < t} := by ext; simp [U]
    rw [eq]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply _) continuous_const
  have co : Convex ℝ U := by
    intro x hx y hy a b ha hb hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have ax := hx i
    have ay := hy i
    rcases ha.eq_or_lt with eq | ax'
    · have eb : b = 1 := by linarith
      rw [← eq, eb]
      linarith
    · linarith [mul_lt_mul_of_pos_left ax ax', mul_le_mul_of_nonneg_left ay.le hb,
        congrArg (fun z : ℝ => z * t) hab]
  have dis : Disjoint U S := Set.disjoint_left.mpr fun x hx hy => h ⟨x,hy,hx⟩
  obtain ⟨f,c,lo,hi⟩ := geometric_hahn_banach_open co op conv dis
  let b : I → ℝ := fun i => f (Pi.single i (1 : ℝ))
  have rep (x : I → ℝ) : f x = avg b x := by
    unfold avg
    calc
      f x = f (∑ i, Pi.single i (x i)) := by rw [Finset.univ_sum_single]
      _ = _ := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        have eq : Pi.single i (x i) = x i • (Pi.single i (1 : ℝ) : I → ℝ) := by
          rw [← Pi.single_smul', smul_eq_mul, mul_one]
        rw [eq, map_smul, smul_eq_mul, mul_comm]
  have pos (i : I) : 0 ≤ b i := by
    by_contra! neg
    let z : I → ℝ := fun _ => t - 1
    have hz : z ∈ U := fun _ => sub_lt_self _ (by norm_num)
    have hcz : 0 < c - f z := sub_pos.mpr (lo z hz)
    let a := (c - f z) / (-b i)
    have ha : 0 < a := div_pos hcz (by linarith)
    have he : a * b i = f z - c := by
      have q : a * (-b i) = c - f z := div_mul_cancel₀ _ (by linarith)
      linarith
    have hza : z - a • Pi.single i (1 : ℝ) ∈ U := by
      intro j
      have hj := hz j
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split <;> linarith
    have bad := lo _ hza
    rw [map_sub, map_smul, smul_eq_mul] at bad
    change f z - a * b i < c at bad
    linarith
  let B := ∑ i, b i
  have hB : 0 < B := by
    have h0 : 0 ≤ B := Finset.sum_nonneg fun i _ => pos i
    by_contra! h'
    have zero : ∀ i, b i = 0 := fun i => (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (fun j _ => pos j)).mp (le_antisymm h' h0) i (Finset.mem_univ _)
    obtain ⟨v,hv⟩ := ne
    have hl := lo (fun _ => t - 1) (fun _ => sub_lt_self t (by norm_num))
    have hh := hi _ hv
    simp [rep, avg, zero] at hl hh
    linarith
  let w : I → ℝ := fun i => B⁻¹ * b i
  have hw : w ∈ Weights I := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr hB.le) (pos i), ?_⟩
    unfold w
    rw [← Finset.mul_sum, inv_mul_cancel₀ hB.ne']
  obtain ⟨v,hv,ht⟩ := dual w hw
  have hw' (y : I → ℝ) : avg w y = B⁻¹ * f y := by
    rw [rep]
    simp only [avg,w,Finset.mul_sum,mul_assoc]
  have hh := hi _ hv
  have hl := lo (fun _ => avg w v) (fun _ => ht)
  have eq := avg_const hw (avg w v)
  rw [hw' (fun _ => avg w v),hw' v] at eq
  rw [hw' v] at hl
  exact (ne_of_lt (hl.trans_le hh)) (mul_left_cancel₀ (inv_ne_zero hB.ne') eq)

end OrderLaws
end
end
