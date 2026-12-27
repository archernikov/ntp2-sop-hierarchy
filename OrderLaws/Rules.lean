module
public import OrderLaws.Budget

/-!
# The universal scheme

On a set of at most n points, for any proper subset relatively closed
under the n functions of level n, ask for a single distribution satisfying
the level-n comparisons on that subset and all earlier inequalities that
involve a point outside it. We work with orders on ℕ, observing only
their restrictions to the finite sets under consideration.
-/

@[expose] public section
noncomputable section
namespace OrderLaws

def Mixed (a : Atom) (B C : Set ℕ) := ¬ a.span ⊆ B ∧ ¬ a.span ⊆ C

namespace Diagram
variable (D : Diagram)

def FreeAt (n : ℕ) (A S : Set ℕ) :=
  ∀ x ∈ A, ∀ y ∈ S, D.names n x y → y ∈ A

def Fresh (A : Set ℕ) (n : ℕ) (μ : Law World) :=
  ∀ a : Atom, a.valid → a.rank = n → a.span ⊆ A → μ.ev (D.cost a) ≤ funds (n+1)

def Rule (S : Set ℕ) (n : ℕ) :=
  ∀ T A : Set ℕ, T.Finite → T ⊆ S → T.ncard ≤ n → A ⊂ T → D.FreeAt n A T →
    ∃ ν : Law World, D.Fresh A n ν ∧
      ∀ a ∈ pool T n, ¬ a.span ⊆ A → ν.ev (D.delta a n) ≤ funds n - gap (funds n) T.ncard

def Legal (S : Set ℕ) (μ : Law World) :=
  D.Paid S μ ∧ ∀ n, D.Rule S n

def Viable (S : Set ℕ) := ∃ μ, D.Legal S μ

structure Funded (S : Set ℕ) (μ : Law World) (n : ℕ) : Prop where
  old : ∀ a ∈ pool S n, D.Large μ n a →
    μ.ev (D.delta a n) ≤ D.credit a n + funds (n+1)
  fresh : D.Fresh S n μ

variable {S A B C : Set ℕ} {μ : Law World} {n : ℕ}

theorem funded (hp : D.Paid S μ) (n : ℕ) : D.Funded S μ n :=
  ⟨fun _ ha _ => D.excess hp ha.1 ha.2.2 n,fun _ ha hr hs =>
    hr ▸ D.label_bound hp ha hs⟩

variable {D}

theorem Fresh.restrict (h : D.Fresh S n μ) (ha : A ⊆ S) : D.Fresh A n μ :=
  fun a hv hr hs => h a hv hr (hs.trans ha)

theorem Rule.restrict (h : D.Rule S n) (hb : B ⊆ S) : D.Rule B n :=
  fun T A hf ht => h T A hf (ht.trans hb)

theorem Legal.restrict (h : D.Legal S μ) (hb : B ⊆ S) : D.Legal B μ :=
  ⟨fun a ha hs => h.1 a ha (hs.trans hb), fun n => (h.2 n).restrict hb⟩

theorem Viable.restrict (h : D.Viable S) (hb : B ⊆ S) : D.Viable B := by
  obtain ⟨μ,h⟩ := h
  exact ⟨μ,h.restrict hb⟩

theorem rule_of_le (f : D.Fresh S n μ)
    (d : ∀ a ∈ pool S n, μ.ev (D.delta a n) ≤ 0) : D.Rule S n := by
  intro T A _ ht _ hA _
  exact ⟨μ,f.restrict (hA.1.trans ht),fun a ha _ =>
    (d a ⟨ha.1,ha.2.1,ha.2.2.trans ht⟩).trans (sub_nonneg.mpr (gap_small n T.ncard))⟩

end Diagram
end OrderLaws
end
end
