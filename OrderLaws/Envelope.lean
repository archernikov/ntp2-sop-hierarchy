module

public import OrderLaws.Law

/-! # Conditional minimization over order patterns -/

@[expose] public section
noncomputable section
namespace OrderLaws
open Finset

variable {I V Ω : Type}

def SmallRange (f : Ω → ℝ) := (Set.range f).Finite

theorem smallRange_avg [Fintype I] {d : I → Ω → ℝ} (h : ∀ i, SmallRange (d i))
    (w : I → ℝ) : SmallRange (fun x => avg w (fun i => d i x)) := by
  let P := (i : I) → ↥(Set.range (d i))
  let (i : I) : Fintype ↥(Set.range (d i)) := Set.Finite.fintype (h i)
  let g : P → ℝ := fun v => avg w (fun i => (v i).1)
  refine (Set.finite_range g).subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨fun i => ⟨d i x, x, rfl⟩,rfl⟩

namespace View
variable (F : View V Ω) (A : Set V)
    {f : Ω → ℝ} (hf : SmallRange f)

include hf in
theorem exists_optimum (x : Ω) :
    ∃ y, F.same A y x ∧ ∀ z, F.same A z x → f y ≤ f z := by
  classical
  let T := {v | ∃ y, F.same A y x ∧ f y = v}
  have fin : T.Finite := Set.Finite.subset hf (by
    rintro v ⟨y,_,hy⟩; exact ⟨y,hy⟩)
  have ne : fin.toFinset.Nonempty :=
    ⟨f x, fin.mem_toFinset.mpr ⟨x,(F.eqv A).refl x,rfl⟩⟩
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image fin.toFinset id ne
  obtain ⟨y,hy,rfl⟩ := fin.mem_toFinset.mp hv
  exact ⟨y,hy, fun z hz => hmin (f z) (fin.mem_toFinset.mpr ⟨z,hz,rfl⟩)⟩

def opt (x : Ω) := Classical.choose (F.exists_optimum A hf x)

theorem opt_same (x : Ω) : F.same A (F.opt A hf x) x :=
  (Classical.choose_spec (F.exists_optimum A hf x)).1

theorem opt_le (x y : Ω) (h : F.same A y x) : f (F.opt A hf x) ≤ f y :=
  (Classical.choose_spec (F.exists_optimum A hf x)).2 y h

def envelope (x : Ω) := f (F.opt A hf x)

theorem envelope_local : F.Local A (F.envelope A hf) := by
  intro x y h
  apply le_antisymm
  · exact F.opt_le A hf _ _ ((F.eqv A).trans (F.opt_same A hf y) ((F.eqv A).symm h))
  · exact F.opt_le A hf _ _ ((F.eqv A).trans (F.opt_same A hf x) h)

theorem envelope_le (x : Ω) : F.envelope A hf x ≤ f x :=
  F.opt_le A hf _ _ ((F.eqv A).refl x)

theorem ev_envelope_le {μ ν : Law Ω} (h : F.SameLaw A μ ν) :
    μ.ev (F.envelope A hf) ≤ ν.ev f := by
  rw [← h _ (F.envelope_local A hf)]
  exact ν.mono (F.envelope_le A hf)

theorem ev_envelope_eq (μ : Law Ω) :
    ∃ ν, F.SameLaw A μ ν ∧ ν.ev f = μ.ev (F.envelope A hf) :=
  ⟨μ.map (F.opt A hf), F.same_map μ (F.opt_same A hf), rfl⟩

end View

/-- Data for one stage, with the earlier allowances already subtracted. -/
structure Costs (V I Ω : Type) where
  view : View V Ω
  μ : Law Ω
  supp : I → Set V
  d : I → Ω → ℝ
  loc : ∀ i, view.Local (supp i) (d i)
  finite : ∀ i, SmallRange (d i)
  bounded : ∀ i x, |d i x| ≤ 2
  osc : ∀ i x y, d i x ≤ d i y + 2

namespace Costs
variable (c : Costs V I Ω)

theorem osc_ev (ν η : Law Ω) (i : I) : η.ev (c.d i) ≤ ν.ev (c.d i) + 2 := by
  have h (x : Ω) : c.d i x - 2 ≤ ν.ev (c.d i) := by
    apply ν.ge_of_forall
    intro y
    linarith [c.osc i x y]
  exact η.le_of_forall (fun x => by linarith [h x])

def frame : Frame V I (Law Ω) where
  base := c.μ
  supp := c.supp
  val := fun ν i => ν.ev (c.d i)
  keep := fun A => c.view.SameLaw A c.μ
  refl := fun _ _ _ => rfl
  mono := fun h p => c.view.same_mono h p
  localVal := fun {_A _ν i} h sub => c.view.same_mono sub h _ (c.loc i)
  osc := c.osc_ev
  mix := fun {_A μ ν t} h h' h₀ h₁ => ⟨μ.mix ν t h₀ h₁, c.view.same_mix h h' h₀ h₁, fun _ => rfl⟩

def vectors (L : Finset I) (A : Set V) : Set (↥L → ℝ) :=
  {x | ∃ ν, c.view.SameLaw A c.μ ν ∧ (fun i : ↥L => ν.ev (c.d i)) = x}

theorem vectors_nonempty (L : Finset I) (A : Set V) : (c.vectors L A).Nonempty :=
  ⟨_,c.μ,fun _ _ => rfl,rfl⟩

theorem vectors_convex (L : Finset I) (A : Set V) : Convex ℝ (c.vectors L A) := by
  rintro _ ⟨ν,hν,rfl⟩ _ ⟨η,hη,rfl⟩ a b ha hb he
  have hb' : b ≤ 1 := by linarith
  refine ⟨ν.mix η b hb hb',c.view.same_mix hν hη hb hb',?_⟩
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Law.mix_ev]
  rw [show 1-b = a by linarith]

def H (L : Finset I) (A : Set V) (w : ↥L → ℝ) : Ω → ℝ :=
  c.view.envelope A (smallRange_avg (d := fun i : ↥L => c.d i) (fun i => c.finite i) w)

theorem weighted_min (L : Finset I) (A : Set V) (w : ↥L → ℝ) :
    ∃ x ∈ c.vectors L A, avg w x = c.μ.ev (c.H L A w) := by
  obtain ⟨ν,hν,h⟩ := c.view.ev_envelope_eq A
    (smallRange_avg (d := fun i : ↥L => c.d i) (fun i => c.finite i) w) c.μ
  rw [Law.ev_avg] at h
  exact ⟨_,⟨ν,hν,rfl⟩,h⟩

theorem weighted_le (L : Finset I) (A : Set V) (w : ↥L → ℝ)
    {x : ↥L → ℝ} (hx : x ∈ c.vectors L A) :
    c.μ.ev (c.H L A w) ≤ avg w x := by
  obtain ⟨ν,hν,rfl⟩ := hx
  have h := c.view.ev_envelope_le A
    (smallRange_avg (d := fun i : ↥L => c.d i) (fun i => c.finite i) w) hν
  rw [Law.ev_avg] at h
  exact h

end Costs
end OrderLaws
end
end
