module
public import GraphLevels.Ladder

/-!
# Unary inp-pattern for the concrete path formulas

In row i take the negation of the i-th path formula at one block and
the (i+1)-st path formula at the next. Both parameter lists are cut off
at width (i+1).
-/
@[expose] public section
noncomputable section
namespace OrderLaws.GraphLevels
open FirstOrder FirstOrder.Language SimplicityViaCuts
open SimplicityViaCuts.Pattern
variable {M : Type} [G.Structure M] {D : Diagram} {T : G.Theory}

abbrev RowVars (i : ℕ) := Bool × Fin (width (i+1))

def coords (i : ℕ) (p : RowVars i) : Bool × ℕ := (p.1,p.2)

def part (i k : ℕ) (b : Bool) : G.Formula (Unit ⊕ RowVars i) :=
  (levelFormula k).relabel (Sum.map id fun j => (b,index (i+1) j))

def rowFormula (i : ℕ) : G.Formula (Unit ⊕ RowVars i) :=
  (part i i false).not ⊓ part i (i+1) true

theorem part_iff {i k : ℕ} (hk : k ≤ i+1) (b : Bool) (x : Unit → M)
    (y : Bool × ℕ → M) :
    Holds (part i k b) x (y ∘ coords i) ↔ Holds (levelFormula k) x (y ∘ Prod.mk b) := by
  let v (j : ℕ) := y (b,index (i+1) j)
  have eq : Sum.elim x (y ∘ coords i) ∘ Sum.map id (fun j => (b,index (i+1) j)) =
      Sum.elim x v := by ext a; cases a <;> rfl
  have e (j : Fin (width k)) : v j = (y ∘ Prod.mk b) j := by
    simp only [v,index, Function.comp_apply, dite_eq_left (j.val_lt_of_le (width_mono.monotone hk))]
  have he : Holds (part i k b) x (y ∘ coords i) ↔ Holds (levelFormula k) x v := by
    unfold Holds part
    rw [Formula.realize_relabel,eq]
  rw [he,level_eval,level_eval]
  simp only [Paths,e]

theorem row_iff (i : ℕ) (x : Unit → M) (y : Bool × ℕ → M) :
    Holds (rowFormula i) x (y ∘ coords i) ↔
     ¬ Holds (levelFormula i) x (y ∘ Prod.mk false) ∧
       Holds (levelFormula (i+1)) x (y ∘ Prod.mk true) := by
  refine Formula.realize_inf.trans (and_congr ?_ (part_iff le_rfl true x y))
  exact not_congr (part_iff (Nat.le_succ i) false x y)

/-- Prescribe height i+1 on the second block chosen in row i. At any
strictly later position this choice requires height only i. -/
theorem choose_pairs {c : ℚ → ℕ → M} (he : AllHeights levelFormula c)
    (f : ℕ → ℕ) :
    ∃ x, ∀ i, Holds (rowFormula i) x (d c i (f i) ∘ coords i) := by
  let p (i : ℕ) : ℚ := SimplicityViaCuts.slot i (2 * f i + 1)
  let g (t : ℚ) (k : ℕ) := ∃ i, (p i = t ∧ k ≤ i+1) ∨ (p i < t ∧ k ≤ i)
  have hg : Allowed g := by
    constructor
    · rintro t k ⟨i,⟨e,h⟩|⟨e,h⟩⟩
      · exact ⟨i,.inl ⟨e,by omega⟩⟩
      · exact ⟨i,.inr ⟨e,by omega⟩⟩
    · rintro s t h k ⟨i,⟨e,l⟩|⟨e,l⟩⟩
      · exact ⟨i,.inr ⟨e.trans_lt h,by omega⟩⟩
      · exact ⟨i,.inr ⟨e.trans h,by omega⟩⟩
  obtain ⟨x,hx⟩ := (he g).mpr hg
  refine ⟨x,?_⟩
  intro i
  apply (row_iff i _ _).mpr
  refine ⟨?_, (hx (p i) _).mpr ⟨i,.inl ⟨rfl,le_rfl⟩⟩⟩
  intro ha
  obtain ⟨j,⟨e,h⟩|⟨e,h⟩⟩ := (hx (SimplicityViaCuts.slot i (2 * f i)) i).mp ha
  · have lt : p j < p i := e.trans_lt (SimplicityViaCuts.slot_mono i (by omega))
    rcases SimplicityViaCuts.slot_lt.mp lt with a|⟨rfl,_⟩
    · have l : p j < SimplicityViaCuts.slot i (2 * f i) := SimplicityViaCuts.slot_early a
      exact l.ne e
    · exact lt.ne rfl
  · rcases SimplicityViaCuts.slot_lt.mp e with a|⟨rfl,a⟩ <;> omega

def PathPattern (T : G.Theory) :=
  ∃ (N : T.ModelType.{0,0,0}) (a : ∀ i, ℕ → RowVars i → N),
    Mutual G a ∧ (∀ i, Inconsistent (Holds (rowFormula i)) 2 (a i)) ∧
      ∀ f : ℕ → ℕ, ∃ x, ∀ i, Holds (rowFormula i) x (a i (f i))

theorem PathPattern.unary (h : PathPattern T) : UnaryInp T := by
  obtain ⟨N,a,h⟩ := h
  exact ⟨N,RowVars,fun _ => inferInstance,rowFormula,a,h⟩

theorem path_pattern (hd : D.Rich) (base : Based D) : PathPattern D.theory := by
  obtain ⟨N,c,hi,he⟩ := path_heights hd base
  refine ⟨N,fun i j => d c i j ∘ coords i, row_types hi coords, ?_, choose_pairs he⟩
  intro i
  apply pair_inconsistent
  intro j k hjk x h₁ h₂
  have a := (row_iff i x (d c i j)).mp h₁
  have b := (row_iff i x (d c i k)).mp h₂
  exact b.1 ((AllHeights.necessary he x).2 (SimplicityViaCuts.slot i (2*j+1)) (SimplicityViaCuts.slot i (2*k))
    (SimplicityViaCuts.slot_mono i (by omega)) i a.2)

end OrderLaws.GraphLevels
end
end
