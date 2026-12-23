module
public import Cuts.Statement

/-!
Countable partial types and unbounded chains. A strict difference is
witnessed in the displayed model. We ask that inclusion also hold in
elementary extensions, so that omitted types cannot create accidental
inclusions. The witnessing family is fixed before the index order is
chosen. Fixed parameters can be repeated in the index tuples.
-/
open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section

variable {L : Language.{0,0}} {M α β δ I : Type} [L.Structure M]

/-- The section at y of a partial type. -/
def Section (φ : δ → L.Formula (α ⊕ β)) (x : α → M) (y : β → M) :=
  ∀ d, Holds (φ d) x y

/-- Strictly increasing sections in elementary extensions. -/
def Increasing [LinearOrder I] (φ : δ → L.Formula (α ⊕ β)) (c : I → β → M) :=
  ∀ i j, i < j →
    (∀ (N : Type) [L.Structure N] (e : M ↪ₑ[L] N) (x : α → N),
      Section φ x (e ∘ c i) → Section φ x (e ∘ c j)) ∧
    ∃ x, Section φ x (c j) ∧ ¬ Section φ x (c i)

/-- Arbitrarily long chains using a fixed parameter-free partial type. -/
def Unbounded (T : L.Theory) (φ : δ → L.Formula (α ⊕ β)) :=
  ∀ (I : Type) [LinearOrder I], ∃ (M : T.ModelType.{0,0,0}) (c : I → β → M), Increasing φ c

/-- Both tuples and the set of formulas may be arbitrary. -/
def TypeOrder (T : L.Theory) :=
  ∃ (α β δ : Type) (φ : δ → L.Formula (α ⊕ β)), Unbounded T φ

/-- One object variable, countably many parameters and formulas. -/
def UnaryOrder (T : L.Theory) :=
  ∃ (β : Type) (_ : Countable β) (φ : ℕ → L.Formula (Unit ⊕ β)), Unbounded T φ

/-- Order indiscernibility in the entire first-order language. -/
def IndSequence (L : Language.{0,0}) {N : Type} [L.Structure N] [LinearOrder I]
    (c : I → β → N) :=
  ∀ (k : ℕ) (f g : Fin k → I), StrictMono f → StrictMono g →
    ∀ ψ : L.Formula (Fin k × β),
      ψ.Realize (fun u => c (f u.1) u.2) ↔ ψ.Realize (fun u => c (g u.1) u.2)

/-- The first false level is the height. When there is no false level
the height is infinite. These two implications say that each column
is an initial segment and that heights can drop by at most one. -/
def Allowed [LinearOrder I] (g : I → ℕ → Prop) :=
  (∀ t i, g t (i+1) → g t i) ∧ ∀ s t, s < t → ∀ i, g s (i+1) → g t i

/-- One sequence of decreasing formulas works for every linear order.
For each order, one model and one indiscernible sequence realize all
admissible profiles simultaneously. -/
def HeightFamily (T : L.Theory) :=
  ∃ (β : Type) (_ : Countable β) (φ : ℕ → L.Formula (Unit ⊕ β)),
    (∀ (N : Type) [L.Structure N] (i : ℕ) (x : Unit → N) (y : β → N),
      Holds (φ (i+1)) x y → Holds (φ i) x y) ∧
    ∀ (I : Type) [LinearOrder I],
      ∃ (M : T.ModelType.{0,0,0}) (c : I → β → M), IndSequence L c ∧
        ∀ g : I → ℕ → Prop, (∃ x, ∀ t i, Holds (φ i) x (c t) ↔ g t i) ↔ Allowed g

end
end SimplicityViaCuts
