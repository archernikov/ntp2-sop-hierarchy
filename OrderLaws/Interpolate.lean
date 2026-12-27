module
public import OrderLaws.Statistics

/-!
# A finite interpolation argument

Choose ordinary signs along a sufficiently fine grid of mixtures.
The prescribed endpoint signs may already use a small allowance.
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open scoped Classical
variable {μ ν : Law World}

def Segment (μ ν ρ : Law World) :=
  ∃ (t : ℝ) (h : 0 ≤ t) (h' : t ≤ 1), ρ = μ.mix ν t h h'

theorem interpolation (color : (Atom → Prop) → Prop) (use : Atom → Prop)
    (q₀ q₁ : Atom → Prop) (no : ¬color q₀) (yes : color q₁)
    {δ : ℝ} (hd : 0 < δ)
    (first : ∀ a, use a → μ.ev (signCost (q₀ a) a) ≤ δ/8)
    (last : ∀ a, use a → ν.ev (signCost (q₁ a) a) ≤ δ/8) :
    ∃ (ρ : Law World) (lo hi : Atom → Prop), Segment μ ν ρ ∧ ¬color lo ∧ color hi ∧
      (∀ a, use a → ρ.ev (signCost (lo a) a) ≤ δ/4) ∧
      (∀ a, use a → ρ.ev (signCost (hi a) a) ≤ δ/4) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (16 / δ)
  have np : (0 : ℝ) < N := lt_trans (by positivity) hN
  have nz : N ≠ 0 := by exact_mod_cast ne_of_gt np
  let t (j : ℕ) : ℝ := (min j N : ℕ) / (N : ℝ)
  have low (j) : 0 ≤ t j := by unfold t; positivity
  have high (j) : t j ≤ 1 := (div_le_one np).mpr (Nat.cast_le.mpr (min_le_right _ _))
  let m (j) := μ.mix ν (t j) (low j) (high j)
  let q (j : ℕ) := if j = 0 then q₀ else if j = N then q₁ else ordinary (m j)
  have q0 : q 0 = q₀ := by simp [q]
  have qN : q N = q₁ := by simp [q,nz]
  have bound (j) (a) (h : use a) : (m j).ev (signCost (q j a) a) ≤ δ/8 := by
    by_cases hz : j = 0
    · subst j
      simpa [m,t,q0,Law.mix_ev] using first a h
    by_cases he : j = N
    · subst j
      simpa [m,t,qN,Law.mix_ev,ne_of_gt np] using last a h
    · rw [show q j = ordinary (m j) by simp [q,hz,he]]
      exact (sign_ordinary _ _).trans (by positivity)
  have ok : ∃ j, color (q j) := ⟨N,by rwa [qN]⟩
  have hn := Nat.find_min' ok (m := N) (by rwa [qN])
  have good := Nat.find_spec ok
  have he : Nat.find ok ≠ 0 := fun h => no (by rwa [h,q0] at good)
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero he
  rw [hj] at hn good
  have bad : ¬color (q j) := Nat.find_min ok (hj ▸ Nat.lt_succ_self _)
  refine ⟨m j,q j,q (j+1),⟨t j,low j,high j,rfl⟩,bad,good,
    fun a h => (bound j a h).trans (by linarith),?_⟩
  intro a h
  let f := signCost (q (j+1) a) a
  have bc : (m (j+1)).ev f ≤ δ/8 := bound (j+1) _ h
  have e : t (j+1) = t j + 1 / (N : ℝ) := by
    unfold t
    rw [min_eq_left hn,min_eq_left (Nat.le_of_succ_le hn),Nat.cast_succ,add_div]
  have d : (m j).ev f = (m (j+1)).ev f + (μ.ev f - ν.ev f) / (N : ℝ) := by
    simp only [m,Law.mix_ev,e]
    ring
  have cap : μ.ev f - ν.ev f ≤ 2 := by
    have u : |μ.ev f| ≤ 1 := sign_bound _ _ _
    have v : |ν.ev f| ≤ 1 := sign_bound _ _ _
    linarith [(abs_le.mp u).2,(abs_le.mp v).1]
  have lim : (μ.ev f - ν.ev f) / (N : ℝ) ≤ δ/8 := by
    rw [div_le_iff₀ np]
    linarith [(div_lt_iff₀ hd).mp hN]
  change (m j).ev f ≤ _
  linarith

end OrderLaws
end
end
