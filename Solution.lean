module
public import Cuts.Cycles
public import Cuts.Pattern
public import GraphLevels

/-!
# The hierarchy in NTP₂ theories

The finite levels follow from the tree dichotomy and the cut construction.
For the strict order property we pass from a chain of type-definable
sections to a pattern in one variable. Strongness rules out this pattern.
The graph constructed in OrderLaws realizes this case under NTP₂.
GraphLevels also gives explicit graph formulas for the finite levels.
-/

open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
public section
variable {L : Language.{0,0}}

/-- Corollary 1.1. Each finite NSOPₙ condition is equivalent to simplicity
in an NTP₂ theory. -/
theorem simple_iff_nsopn (T : L.Theory) (h : ¬ TP₂ T) (n : ℕ) (hn : 1 ≤ n) :
    ¬ TP T ↔ ¬ SOPn T n := by
  rcases n with _ | _ | _ | n
  · omega
  · exact (low_collapse T h).1
  · exact (low_collapse T h).2
  · exact collapse_via_ladder T h (n+3) (by omega)

/-- Corollary 5.6 and Theorem 6.1. A nonsimple NTP₂ theory with NSOP
has a unary inp-pattern of depth ω with mutually indiscernible,
2-inconsistent rows. -/
theorem unary_inp_of_ntp2_nsop (T : L.Theory) (h : ¬ TP₂ T) (ns : ¬ SOP T)
    (ht : TP T) : UnaryInp T := by
  have hu := (unary_chain T h).mp ht
  have ho := (unary_reduction T).mpr hu
  exact ((heights T ns).mp ho).unary_inp

/-- Corollary 6.3. A strong theory is simple if and only if it is NSOP. -/
theorem strong_collapse (T : L.Theory) (h : ¬ Inp T) : ¬ TP T ↔ ¬ SOP T := by
  refine ⟨fun hs hp => hs (strict_tp hp), fun ns ht => ?_⟩
  have nt : ¬ TP₂ T := fun e => h (tp₂_inp e)
  exact h (unary_inp_of_ntp2_nsop T nt ns ht).inp

/-- A countable oriented graph whose theory is NSOP, NTP₂ and nonsimple.
The forward chain is indexed by the rationals. The theory has every finite SOPₙ and a unary inp-pattern of depth ω. -/
theorem graph_counterexample :
    ∃ R : ℕ → ℕ → Prop,
      (∀ a b, R a b → ¬ R b a) ∧
      (∀ a b c, R a b → R b c → ¬ R c a) ∧
      (∃ f : Rat ↪ ℕ, ∀ a b, a < b → R (f a) (f b)) ∧
      (graphTheory R).IsComplete ∧ ¬ SOP (graphTheory R) ∧
      ¬ TP₂ (graphTheory R) ∧ TP (graphTheory R) ∧
      (∀ n : ℕ, 1 ≤ n → SOPn (graphTheory R) n) ∧
      UnaryInp (graphTheory R) := by
  obtain ⟨R, asymm, tri, chain, cp, ns, nt, tp, _⟩ := graph_with_explicit_levels
  refine ⟨R, asymm, tri, chain, cp, ns, nt, tp, ?_, unary_inp_of_ntp2_nsop _ nt ns tp⟩
  intro n hn
  by_contra h
  exact (simple_iff_nsopn _ nt n hn).mpr h tp

/-- Ordinary NSOP and NTP₂ together do not imply simplicity. -/
theorem nsop_ntp2_not_simple :
    ∃ (L : Language.{0,0}) (T : L.Theory), T.IsComplete ∧ ¬ SOP T ∧ ¬ TP₂ T ∧ TP T := by
  obtain ⟨R, _, _, _, cp, ns, nt, tp, _, _⟩ := graph_counterexample
  exact ⟨OrderLaws.G, graphTheory R, cp, ns, nt, tp⟩

end
end SimplicityViaCuts
