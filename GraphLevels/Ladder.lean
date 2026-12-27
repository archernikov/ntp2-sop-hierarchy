module
public import GraphLevels.Formulas
public import Cuts.Pattern

/-!
# The explicit decreasing formulas as a scale

To use the height theorem with the first path formula at level zero,
prepend a single weaker formula. Its forward implication follows from
the exclusion of directed four-cycles.
-/
@[expose] public section
noncomputable section
namespace OrderLaws.GraphLevels
open FirstOrder FirstOrder.Language SimplicityViaCuts Atom
variable {D : Diagram}

def ladder : ℕ → G.Formula (Unit ⊕ ℕ)
  | 0 => levelFormula 0 ⊔ (arrowFormula (.inr 0) (.inl ())).not
  | i+1 => levelFormula i

theorem bottom [G.Structure M] (x : Unit → M) (y : ℕ → M) :
    Holds (ladder 0) x y ↔ Holds (levelFormula 0) x y ∨ ¬link (y 0) (x ()) := by
  unfold Holds
  rw [ladder,Formula.realize_sup,Formula.realize_not,arrow_eval]
  rfl

theorem ladder_down : GlobalDown ladder := by
  rintro M _ (_|i) x y h
  · exact (bottom _ _).mpr (.inl h)
  · exact (level_eval i x y).mpr
      (((level_eval (i+1) x y).mp h).down (width_mono.monotone (Nat.le_succ _)))

theorem ladder_frames (hd : D.Rich) (base : Based D) :
    letI := D.graph
    Frames ladder (fun _ => block) := by
  let := D.graph
  intro m i j hij hjm
  constructor
  · rintro (_|k) x hx
    · apply (bottom _ _).mpr
      right
      intro bad
      obtain ⟨v,_,e⟩ := (level_truth D 0 x (block i)).mp hx
      let a : Fin (width 0) := ⟨0,width_pos 0⟩
      exact hd.noSquare (e a).1 ((e a).2 a)
        (base.arrow ((block_ok i).base a) ((block_ok j).base 0) (block_earlier hij a 0)) bad
    · exact (level_truth D k x (block j)).mpr
        (push hd base hij k _ ((level_truth D (k+1) x (block i)).mp hx))
  · cases m with
    | zero => omega
    | succ m =>
      refine ⟨fun _ => ratIndex j, (level_truth D m _ _).mpr (holds_later base j m), ?_⟩
      intro hx
      rcases (bottom _ _).mp hx with ha|ha
      · exact fails_earlier hd base hij ((level_truth D 0 _ _).mp ha)
      · exact ha (base.chain (place_upper hij 0))

/-- On a suitable indiscernible sequence, every profile allowed by
monotonicity and the one-step implication occurs. -/
theorem path_heights (hd : D.Rich) (base : Based D) :
    ∃ (M : D.theory.ModelType.{0,0,0}) (c : ℚ → ℕ → M),
      IndSequence G c ∧ AllHeights levelFormula c := by
  let := D.graph
  let : ℕ ⊨ D.theory := model_completeTheory
  have scaled : ∃ (M : D.theory.ModelType.{0,0,0}) (c : ℚ → ℕ → M),
      IndSequence G c ∧ Scaled ladder c := by
    have : Power.Model (EM.stages ℚ) ℕ ⊨ D.theory := Power.model _ _
    exact ⟨.of D.theory (Power.Model (EM.stages ℚ) ℕ),EM.line ℚ (fun _ => block),
      EM.line_ind _,EM.line_scaled (ladder_frames hd base) ladder_down⟩
  obtain ⟨N,c,hi,hc⟩ := scaled
  have : OmegaPower N ⊨ D.theory := power_model _
  let e : N ↪ₑ[G] OmegaPower N := diagonalEmbedding G
  have he := IndSequence.map hi e
  exact ⟨.of D.theory (OmegaPower N),fun q => e ∘ c q,he,
    rational_heights hd.nsop ladder_down he (Scaled.map hc e) power_sat⟩

end OrderLaws.GraphLevels
end
end
