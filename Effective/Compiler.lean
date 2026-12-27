module
public import Effective.Atomic

/-!
# Compiling formulas to finite tests
-/
@[expose] public section
namespace OrderLaws.Effective
open FirstOrder FirstOrder.Language

variable {r k : ℕ}

def atomic (a : Indexed.Relations k) (ts : Fin k → Input r) : Program r :=
  relation a.val (ts ∘ Fin.cast a.property)

theorem atomic_correct (a : Indexed.Relations k) (ts : Fin k → Input r) :
    (atomic a ts).Correct (decode.onBoundedFormula (.rel a ts)) := by
  change {s : Rel // s.arity = k} at a
  obtain ⟨a,rfl⟩ := a
  exact rel_correct a ts

def implication (P Q : Program r) : Program r :=
  ⟨max P.depth Q.depth,
    fun T u => decide (P.run T u = true → Q.run T u = true)⟩

theorem implication_correct {P Q : Program r} {φ ψ : LStar.BoundedFormula Empty r}
    (hp : P.Correct φ) (hq : Q.Correct ψ) : (implication P Q).Correct (.imp φ ψ) := by
  intro T D v hd h
  change decide (P.run T v = true → Q.run T v = true) = true ↔ _
  rw [decide_eq_true_eq,Diagram.sat_imp]
  exact imp_congr (hp T D v hd (h.mono (le_max_left ..) Set.Subset.rfl))
    (hq T D v hd (h.mono (le_max_right ..) Set.Subset.rfl))

def compile : ∀ {r}, Indexed.BoundedFormula Empty r → Program r
  | _, .falsum => ⟨0,fun _ _ => false⟩
  | _, .equal t s => equal t s
  | _, .rel a ts => atomic a ts
  | _, .imp φ ψ => implication (compile φ) (compile ψ)
  | _, .all φ => (compile φ).universal

theorem correct (φ : Indexed.BoundedFormula Empty r) :
    (compile φ).Correct (decode.onBoundedFormula φ) := by
  induction φ with
  | falsum => exact fun _ _ _ _ _ => iff_of_false Bool.false_ne_true id
  | equal t s => exact equal_correct t s
  | rel a ts => exact atomic_correct a ts
  | imp _ _ h g => exact implication_correct h g
  | all _ h => exact Program.universal_correct h

end OrderLaws.Effective
end
