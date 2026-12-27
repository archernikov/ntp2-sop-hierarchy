module
public import OrderLaws.Net
public import OrderLaws.Layer

/-!
# Laws and restrictions

On a finite outcome space a law is a positive unital linear functional.
The lemmas about mixtures and pushforwards do not need finiteness.
-/

@[expose] public section
noncomputable section
namespace OrderLaws
open Finset

structure Law (Ω : Type) where
  ev : (Ω → ℝ) →ₗ[ℝ] ℝ
  mono : Monotone ev
  const : ∀ a : ℝ, ev (fun _ => a) = a

namespace Law
variable {Ω Ψ I : Type} (μ : Law Ω)

def pure (x : Ω) : Law Ω where
  ev := LinearMap.proj x
  mono := fun _ _ h => h x
  const _ := rfl

def mix (ν : Law Ω) (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : Law Ω where
  ev := (1 - t) • μ.ev + t • ν.ev
  mono := by
    intro x y h
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (μ.mono h) (sub_nonneg.mpr h₁))
      (mul_le_mul_of_nonneg_left (ν.mono h) h₀)
  const a := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, μ.const, ν.const]
    ring

theorem mix_ev (ν : Law Ω) (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (g : Ω → ℝ) :
    (μ.mix ν t h₀ h₁).ev g = (1-t) * μ.ev g + t * ν.ev g := rfl

def map (f : Ω → Ψ) : Law Ψ where
  ev := μ.ev.comp (LinearMap.funLeft ℝ ℝ f)
  mono := fun _ _ h => μ.mono (show _ ≤ _ from fun ω => h (f ω))
  const a := μ.const a

theorem map_ev (f : Ω → Ψ) (h : Ψ → ℝ) :
    (μ.map f).ev h = μ.ev (fun ω => h (f ω)) := rfl

theorem le_of_forall {f : Ω → ℝ} {t : ℝ} (hf : ∀ ω, f ω ≤ t) :
    μ.ev f ≤ t :=
  (μ.mono (show f ≤ (fun _ => t) from hf)).trans_eq (μ.const t)

theorem ge_of_forall {f : Ω → ℝ} {t : ℝ} (hf : ∀ ω, t ≤ f ω) :
    t ≤ μ.ev f :=
  (μ.const t).symm.trans_le (μ.mono (show (fun _ => t) ≤ f from hf))

theorem abs_ev_le {f : Ω → ℝ} {t : ℝ} (hf : ∀ ω, |f ω| ≤ t) :
    |μ.ev f| ≤ t :=
  abs_le.mpr ⟨μ.ge_of_forall fun ω => (abs_le.mp (hf ω)).1,
    μ.le_of_forall fun ω => (abs_le.mp (hf ω)).2⟩

theorem ev_avg [Fintype I] (w : I → ℝ) (f : I → Ω → ℝ) :
    μ.ev (fun ω => avg w (fun i => f i ω)) = avg w (fun i => μ.ev (f i)) := by
  have eq : (fun ω => avg w (fun i => f i ω)) = ∑ i, w i • f i := by
    ext ω
    simp [avg,Finset.sum_apply]
  rw [eq, map_sum]
  simp [avg]

theorem ev_shift (f : Ω → ℝ) (c : ℝ) :
    μ.ev (fun ω => f ω - c) = μ.ev f - c := by
  change μ.ev (f - fun _ => c) = _
  rw [map_sub, μ.const]

theorem ev_test (f : Ω → ℝ) (c : ℝ) :
    μ.ev (fun ω => (f ω - c)/4) = (μ.ev f - c)/4 := by
  have eq : (fun ω => (f ω - c)/4) = (4:ℝ)⁻¹ • (fun ω => f ω - c) := by
    ext ω
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [eq,map_smul,smul_eq_mul, μ.ev_shift]
  ring

theorem ev_neg (f : Ω → ℝ) : μ.ev (fun ω => -f ω) = -μ.ev f :=
  map_neg μ.ev f

end Law

/-- Two outcomes agree on the order they induce on a retained set. -/
structure View (V Ω : Type) where
  same : Set V → Ω → Ω → Prop
  eqv : ∀ A, Equivalence (same A)
  mono : ∀ {A B x y}, A ⊆ B → same B x y → same A x y

namespace View
variable {V Ω : Type} (F : View V Ω)

def Local (A : Set V) (g : Ω → ℝ) :=
  ∀ ⦃x y⦄, F.same A x y → g x = g y

def SameLaw (A : Set V) (μ ν : Law Ω) :=
  ∀ g, F.Local A g → ν.ev g = μ.ev g

theorem same_mono {A B : Set V} {μ ν : Law Ω} (h : A ⊆ B) (p : F.SameLaw B μ ν) :
    F.SameLaw A μ ν :=
  fun g hg => p g (fun _ _ hxy => hg (F.mono h hxy))

theorem same_mix {A : Set V} {μ ν η : Law Ω} {t : ℝ}
    (p : F.SameLaw A μ ν) (q : F.SameLaw A μ η) (h : 0 ≤ t) (h' : t ≤ 1) :
    F.SameLaw A μ (ν.mix η t h h') := by
  intro g hg
  rw [Law.mix_ev, p _ hg, q _ hg]
  ring

theorem same_map {A : Set V} (μ : Law Ω) {f : Ω → Ω} (hf : ∀ x, F.same A (f x) x) :
    F.SameLaw A μ (μ.map f) := by
  intro g hg
  rw [Law.map_ev, show (fun ω => g (f ω)) = g from funext (fun x => hg (hf x))]

end View
end OrderLaws
end
end
