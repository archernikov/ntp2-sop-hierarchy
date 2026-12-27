module
public import OrderLaws.Profiles

/-!
# Quantizing the expectations of all the local observables

One mesh works simultaneously for all laws and tuples.
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open scoped Classical

variable {I J : Type} {n : ℕ} {ε : ℝ} {p : Perm} {a : Atom} {μ ν : Law World}
  {u v : I → ℕ}

def stats (μ : Law World) (n : ℕ) (u : I → ℕ) (t : TestOn I n) : ℝ :=
  μ.ev (t.atTuple u).pay

def Close (μ : Law World) (n : ℕ) (ε : ℝ) (u v : I → ℕ) :=
  ∀ t : TestOn I n, |stats μ n u t - stats μ n v t| ≤ ε

theorem stats_bd (μ : Law World) (n : ℕ) (u : I → ℕ) (t : TestOn I n) :
    |stats μ n u t| ≤ 1 := μ.abs_ev_le (t.atTuple u).bd

theorem Close.symm (h : Close μ n ε u v) : Close μ n ε v u := by
  intro t
  rw [abs_sub_comm]
  exact h t

theorem Close.refl (μ : Law World) (n : ℕ) (h : 0 ≤ ε) (u : I → ℕ) :
    Close μ n ε u u := fun _ => by rwa [sub_self,abs_zero]

theorem stats_go (μ : Law World) (n : ℕ) (t : TestOn I n) (h : Carries p u v) :
    stats (μ.pull p) n u t = stats μ n v t := by
  unfold stats
  rw [Atom.pay_pull,t.go h]

theorem Close.go {u' v' : I → ℕ} (h : Close μ n ε u' v')
    (hu : Carries p u u') (hv : Carries p v v') :
    Close (μ.pull p) n ε u v := by
  intro t
  rw [stats_go _ _ _ hu,stats_go _ _ _ hv]
  exact h t

theorem Close.mix (h : Close μ n ε u v) (g : Close ν n ε u v)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Close (μ.mix ν r hr hr') n ε u v := by
  intro t
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h t)
  obtain ⟨g₁,g₂⟩ := abs_le.mp (g t)
  simp only [stats] at h₁ h₂ g₁ g₂
  simp only [stats,Law.mix_ev]
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr'),mul_le_mul_of_nonneg_left g₁ hr]
  · linarith [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hr'),mul_le_mul_of_nonneg_left g₂ hr]

theorem Close.atom (h : Close μ n ε u v) (hp : Carries p u v) (ha : a ∈ pool (Set.range u) n) :
    |μ.ev a.pay - μ.ev (a.go p).pay| ≤ ε := by
  obtain ⟨t,rfl⟩ := represents ha
  rw [t.go hp]
  exact h t

theorem Close.transport (h : Close μ n ε u v) (hp : Carries p u v)
    (ha : a ∈ pool (Set.range u) n) (q : Prop) :
    μ.ev (signCost q (a.go p)) ≤ μ.ev (signCost q a) + ε := by
  obtain ⟨lo,hi⟩ := abs_le.mp (h.atom hp ha)
  unfold signCost
  by_cases hq : q
  · simp only [ite_eq_left hq]
    linarith
  · simp only [ite_eq_right hq, Law.ev_neg]
    linarith

theorem sign_bound (a : Atom) (q : Prop) (μ : Law World) : |μ.ev (signCost q a)| ≤ 1 := by
  apply μ.abs_ev_le
  intro o
  unfold signCost
  split <;> simpa using a.bd o

/-- A finite coloring detecting the given precision. -/
theorem bins (I : Type) [Finite I] (n : ℕ) (hε : 0 < ε) :
    ∃ (K : Type) (_ : Finite K) (color : Law World → (I → ℕ) → K),
      ∀ μ u v, color μ u = color μ v → Close μ n ε u v := by
  obtain ⟨s,_,hs⟩ := lower_grid (TestOn I n) hε
  have f (μ) (u) : ∃ t : ↥s, ∀ i, t.val i ≤ stats μ n u i ∧ stats μ n u i ≤ t.val i + ε := by
    obtain ⟨t,ht,h⟩ := hs (stats μ n u) (stats_bd _ _ _)
    exact ⟨⟨t,ht⟩,h⟩
  choose color hc using f
  refine ⟨↥s,inferInstance,color,?_⟩
  intro μ u v eq i
  have hh := hc μ u i
  rw [eq] at hh
  exact abs_le.mpr ⟨by linarith [hc μ v i],by linarith [hc μ v i]⟩

end OrderLaws
end
end
