module
public import GraphLevels.Formulas

/-! # Finite cycles and the strict chain of type-definable sections -/
@[expose] public section
noncomputable section
namespace OrderLaws.GraphLevels
open SimplicityViaCuts
variable {R : ℕ → ℕ → Prop} {D : Diagram} {k : ℕ}

/-- The first edge supplies one element that cannot traverse the
remaining edges and return to the start. -/
theorem no_return {z : ℕ → ℕ → ℕ} (eq : z (k+1) = z 0)
    (chain : ∀ i < k+1, Step R k (z i) (z (i+1))) : False := by
  obtain ⟨x,hx,hn⟩ := (chain 0 (Nat.succ_pos _)).2
  have walk (i : ℕ) (hi : i ≤ k) : Level R (k-i) x (z (i+1)) := by
    induction i with
    | zero => simpa only [Nat.sub_zero] using hx
    | succ i ih =>
      apply (chain (i+1) (by omega)).1 (k-(i+1)) (by omega) x
      rw [show k-(i+1)+1 = k-i by omega]
      exact ih (by omega)
  have last := walk k le_rfl
  rw [Nat.sub_self,eq] at last
  exact hn last

theorem finite_levels (hd : D.Rich) (base : Based D) (k : ℕ) :
    OrderedWithoutCycle (D.holds (stepFormula k)) (k+1) := by
  constructor
  · refine ⟨fun i => take k (block i),?_⟩
    intro i j h
    apply (step_truth _ _ _ _).mpr
    constructor
    · intro l hl x hx
      exact (level_take D.R hl.le x (block j)).mpr
        (push hd base h l x ((level_take D.R hl x (block i)).mp hx))
    · exact ⟨ratIndex j,(level_take D.R le_rfl _ _).mpr (holds_later base j k),
        fun g => fails_earlier hd base h ((level_take D.R (Nat.zero_le k) _ _).mp g)⟩
  · rintro ⟨z,eq,e⟩
    apply no_return (R := D.R) (k := k) (z := fun i => z i ∘ index k)
    · rw [eq]
    · exact fun i hi => (step_truth _ _ _ _).mp (e i hi)

/-- The clauses refer directly to the graph language and to its ordinary
first-order interpretations on the natural numbers. -/
def Explicit (R : ℕ → ℕ → Prop) :=
  letI := graphStructure R
  (∀ k, OrderedWithoutCycle (Holds (M := ℕ) (stepFormula k)) (k+1)) ∧
  (∀ i (x : Unit → ℕ) (y : ℕ → ℕ),
    Holds (levelFormula i) x y ↔ Level R i (x ()) y) ∧
  (∀ s t, s < t → ∀ m N, 0 < m → 2*m^2+4*m+1 ≤ N →
    ∀ x, Paths R N x (block s) → Paths R m x (block t)) ∧
  (∀ s t, s < t →
    (∀ x, Section R x (block s) → Section R x (block t)) ∧
    ∃ x, Section R x (block t) ∧ ¬Section R x (block s))

theorem explicit_of_based (hd : D.Rich) (base : Based D) : Explicit D.R :=
  ⟨finite_levels hd base,level_truth D,
    fun _ _ h _ _ hm hw _ => shift hd base (block_ok _) (block_ok _) (block_earlier h) hm hw,
    fun _ _ h => strict_section hd base h⟩

end OrderLaws.GraphLevels
end
end
