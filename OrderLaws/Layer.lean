module

public import OrderLaws.Margins
public import Mathlib.Tactic.Push
public import Mathlib.Data.Finset.Card

/-!
# Amalgamation at a single level

The ground set of vertices is arbitrary. An index stands for one actual
signed application of a label. Its value is the expected cost *minus*
the allowance at earlier levels.

The retained set may include vertices outside a rule's support. They
remain fixed. This formulation uses the ability to paste laws over
their common marginal.
-/

@[expose] public section
noncomputable section
namespace OrderLaws

/-- Affine variation of a family of statistics around one law. -/
structure Frame (V I W : Type) where
  base : W
  supp : I → Set V
  val : W → I → ℝ
  keep : Set V → W → Prop
  refl : ∀ A, keep A base
  mono : ∀ {A B ν}, A ⊆ B → keep B ν → keep A ν
  localVal : ∀ {A ν i}, keep A ν → supp i ⊆ A → val ν i = val base i
  osc : ∀ μ ν i, val ν i ≤ val μ i + 2
  mix : ∀ {A μ ν t}, keep A μ → keep A ν → 0 ≤ t → t ≤ 1 →
    ∃ ζ, keep A ζ ∧ ∀ i, val ζ i = (1 - t) * val μ i + t * val ν i

variable {V I W : Type}

namespace Frame

def vertices (F : Frame V I W) (L : Finset I) : Set V :=
  {x | ∃ i ∈ L, x ∈ F.supp i}

def Permit (F : Frame V I W) (N : V → V → Prop) (L : Finset I) (A : Set V) :=
  (∀ i ∈ L, ∃ x ∈ F.supp i, x ∉ A) ∧
  (∀ x ∈ F.vertices L, x ∈ A → ∀ y ∈ F.vertices L, N x y → y ∈ A)

def Feasible (F : Frame V I W) (L : Finset I) (A : Set V) (t : ℝ) :=
  ∃ ν : W, F.keep A ν ∧ ∀ i ∈ L, F.val ν i ≤ t

variable (F : Frame V I W)
  {N : V → V → Prop} {L K : Finset I} {A : Set V}

theorem vertices_mono (h : K ⊆ L) : F.vertices K ⊆ F.vertices L := by
  rintro x ⟨i,hi,hx⟩
  exact ⟨i, h hi, hx⟩

theorem permit_mono (h : K ⊆ L) (p : F.Permit N L A) : F.Permit N K A :=
  ⟨fun i hi => p.1 i (h hi), fun x hx ha y hy hxy =>
    p.2 x (F.vertices_mono h hx) ha y (F.vertices_mono h hy) hxy⟩

theorem supp_sub {i : I} (hi : i ∈ L) : F.supp i ⊆ F.vertices L :=
  fun _ hx => ⟨i,hi,hx⟩

theorem feasible_mono {a b : ℝ} (p : F.Feasible L A a) (h : a ≤ b) :
    F.Feasible L A b := by
  obtain ⟨ν, hν, hL⟩ := p
  exact ⟨ν,hν,fun i hi => (hL i hi).trans h⟩

end Frame

/-- The two numerical conclusions of the finite projection tests.
The predicate `ok` lets us restrict to the lists handled at this level. -/
structure Layer (V I W : Type) extends Frame V I W where
  s : Step
  names : V → V → Prop
  ok : Finset I → Prop
  hered : ∀ {L K}, K ⊆ L → ok L → ok K
  cap : ∀ {L}, ok L → L.card ≤ s.M
  bound : ∀ i, val base i ≤ s.δ + s.tail
  owner : ∀ i, s.δ/2 < val base i → ∃ x ∈ supp i, ∀ y ∈ supp i, x ≠ y → names x y
  pass : Finset I → Set V → Prop
  sound : ∀ {L A}, ok L → L.Nonempty → toFrame.Permit names L A → pass L A →
    toFrame.Feasible L A (s.δ - gap s.δ L.card)
  forced : ∀ {L A}, ok L → L.Nonempty → toFrame.Permit names L A →
    toFrame.Feasible L A (s.δ - 3 * gap s.δ L.card) → pass L A

namespace Layer
variable (D : Layer V I W)

def Large (i : I) := D.s.δ/2 < D.val D.base i

def On (B : Set V) :=
  ∀ L A, D.ok L → L.Nonempty → D.Permit D.names L A →
    D.vertices L ⊆ B → D.pass L A

def Legal := ∀ L A, D.ok L → L.Nonempty → D.Permit D.names L A → D.pass L A

/-- A shortest failure must use only large atoms. -/
theorem of_large
    (h : ∀ L A, D.ok L → L.Nonempty → D.Permit D.names L A →
        (∀ i ∈ L, D.Large i) → D.pass L A) :
    D.Legal := by
  classical
  intro L
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    intro A ho hn hp
    by_cases hall : ∀ i ∈ L, D.Large i
    · exact h L A ho hn hp hall
    push Not at hall
    obtain ⟨i,hi,hl⟩ := hall
    let K := L.erase i
    have hk : K ⊂ L := Finset.erase_ssubset hi
    have card : K.card + 1 = L.card := Finset.card_erase_add_one hi
    have hsub := (Finset.ssubset_def.mp hk).1
    have wf : D.Feasible K A (D.s.δ - gap D.s.δ K.card) := by
      by_cases ne : K.Nonempty
      · have ho' := D.hered hsub ho
        have hp' := D.toFrame.permit_mono hsub hp
        exact D.sound ho' ne hp' (ih K hk A ho' ne hp')
      · exact ⟨D.base, D.refl A, fun j hj => (ne ⟨j,hj⟩).elim⟩
    obtain ⟨ν,hν,red⟩ := wf
    obtain ⟨ζ,hζ,mix⟩ := D.mix (D.refl A) hν
      (D.s.weight_01 K.card).1 (D.s.weight_01 K.card).2
    apply D.forced ho hn hp
    refine ⟨ζ,hζ,?_⟩
    intro j hj
    rw [mix, ← card]
    by_cases eq : j = i
    · subst j
      exact D.s.light (D.osc _ _ _) (le_of_not_gt hl)
    · have hm : K.card + 1 ≤ D.s.M := card.trans_le (D.cap ho)
      exact D.s.improve hm (D.bound j) (red j (Finset.mem_erase.mpr ⟨eq,hj⟩))

end Layer
end OrderLaws
end
end
