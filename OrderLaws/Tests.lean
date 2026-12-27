module

public import OrderLaws.Amalgam
public import OrderLaws.Envelope

/-! # From the individual test labels to the amalgamation theorem -/
@[expose] public section
noncomputable section
namespace OrderLaws
variable {V I Ω : Type}

namespace Costs
variable (c : Costs V I Ω) (s : Step)

/-- The actual signed test payoff before a sign is chosen. -/
def test (L : Finset I) (A : Set V) (w : ↥L → ℝ) (o : Ω) :=
  (c.H L A w o - (s.δ - 2 * gap s.δ L.card))/4

theorem test_bound {L : Finset I} {A : Set V} {w : ↥L → ℝ} (hw : w ∈ Weights ↥L)
    (o : Ω) : |c.test s L A w o| ≤ 1 := by
  have h (x : Ω) : |avg w (fun i : ↥L => c.d i x)| ≤ 2 := by
    exact abs_le.mpr ⟨le_avg hw (fun i => (abs_le.mp (c.bounded i x)).1),
      avg_le hw (fun i => (abs_le.mp (c.bounded i x)).2)⟩
  have hb : |c.H L A w o| ≤ 2 := h _
  unfold test
  rw [abs_le] at hb ⊢
  constructor <;> linarith [gap_pos s.pos L.card, gap_le s.pos s.small L.card, s.small]

theorem test_local (L : Finset I) (A : Set V) (w : ↥L → ℝ) :
    c.view.Local A (c.test s L A w) := by
  intro x y h
  have e : c.H L A w x = c.H L A w y :=
    c.view.envelope_local A (smallRange_avg (d := fun i : ↥L => c.d i)
      (fun i => c.finite i) w) h
  unfold test
  rw [e]

theorem sound {L : Finset I} {A : Set V} (hc : L.card ≤ s.M)
    (yes : ∀ w ∈ (s.net ↥L).points, c.μ.ev (c.test s L A w) ≤ s.tail) :
    c.frame.Feasible L A (s.δ - gap s.δ L.card) := by
  have bound : ∀ x ∈ c.vectors L A, ∀ i, |x i| ≤ 2 := by
    rintro _ ⟨ν,_,rfl⟩ i
    exact ν.abs_ev_le (c.bounded i)
  have hm (w) (hw : w ∈ (s.net ↥L).points) :
      ∃ x ∈ c.vectors L A, avg w x ≤ s.δ - 2 * gap s.δ L.card + 4 * s.tail := by
    obtain ⟨x,hx,e⟩ := c.weighted_min L A w
    refine ⟨x,hx,?_⟩
    have hy := yes w hw
    unfold test at hy
    rw [Law.ev_test] at hy
    linarith
  obtain ⟨x,⟨ν,hν,rfl⟩,hh⟩ := s.joint hc (s.net ↥L) (c.vectors L A)
    (c.vectors_convex L A) (c.vectors_nonempty L A) bound hm
  exact ⟨ν,hν,fun i hi => hh ⟨i,hi⟩⟩

theorem forced {L : Finset I} {A : Set V} (hc : L.card ≤ s.M)
    (hf : c.frame.Feasible L A (s.δ - 3 * gap s.δ L.card))
    {w : ↥L → ℝ} (hw : w ∈ (s.net ↥L).points) :
    c.μ.ev (fun o => -c.test s L A w o) > s.tail := by
  obtain ⟨ν,hν,hv⟩ := hf
  let x : ↥L → ℝ := fun i => ν.ev (c.d i)
  have hx : x ∈ c.vectors L A := ⟨ν,hν,rfl⟩
  have hx' (i : ↥L) : x i ≤ s.δ - 3 * gap s.δ L.card := hv _ i.2
  have h := (c.weighted_le L A w hx).trans_lt (s.force hc hx' ((s.net ↥L).prob w hw))
  rw [Law.ev_neg]
  unfold test
  rw [Law.ev_test]
  linarith

end Costs

/-- Input conditions for an actual stage. Only the sign allowance for
the new tests is assumed here. Both conclusions needed by Layer are proved. -/
structure Stage (V I Ω : Type) where
  s : Step
  c : Costs V I Ω
  names : V → V → Prop
  ok : Finset I → Prop
  hered : ∀ {L K}, K ⊆ L → ok L → ok K
  cap : ∀ {L}, ok L → L.card ≤ s.M
  bound : ∀ i, c.μ.ev (c.d i) ≤ s.δ + s.tail
  owner : ∀ i, s.δ/2 < c.μ.ev (c.d i) →
    ∃ x ∈ c.supp i, ∀ y ∈ c.supp i, x ≠ y → names x y
  yes : ∀ (L : Finset I), Set V → (↥L → ℝ) → Prop
  signs : ∀ {L A}, ok L → L.Nonempty → c.frame.Permit names L A →
    ∀ w ∈ (s.net ↥L).points,
      (yes L A w → c.μ.ev (c.test s L A w) ≤ s.tail) ∧
      (¬yes L A w → c.μ.ev (fun o => -c.test s L A w o) ≤ s.tail)

namespace Stage
variable (D : Stage V I Ω)
def layer : Layer V I (Law Ω) where
  toFrame := D.c.frame
  s := D.s
  names := D.names
  ok := D.ok
  hered := D.hered
  cap := D.cap
  bound := D.bound
  owner := D.owner
  pass := fun L A => ∀ w ∈ (D.s.net ↥L).points, D.yes L A w
  sound := fun h ne hA hp => D.c.sound D.s (D.cap h)
    (fun w hw => (D.signs h ne hA w hw).1 (hp w hw))
  forced := by
    intro L A h ne hA hf w hw
    by_contra hn
    exact (not_le_of_gt (D.c.forced D.s (D.cap h) hf hw)) ((D.signs h ne hA w hw).2 hn)

theorem amalgam {B C : Set V} (hB : D.layer.On B) (hC : D.layer.On C)
    (closed : ∀ x ∈ B, ∀ y, D.names x y → y ∈ B)
    (noMixed : ∀ i, D.s.δ / 2 < D.c.μ.ev (D.c.d i) →
      D.c.supp i ⊆ B ∨ D.c.supp i ⊆ C) : D.layer.Legal :=
  D.layer.amalgam hB hC closed noMixed

end Stage
end OrderLaws
end
end
