module
public import OrderLaws.Elimination

/-!
# The two formulas for finite diagrams

The variables are indexed by the set S of vertices. A function value
outside S is undefined in the finite diagram. The full formula records
this by inequalities. The formula in the conclusion of an extension
axiom omits those inequalities. Each formula includes both signs of
the relational atoms and the distinctness of the vertices.
-/

@[expose] public section
noncomputable section
namespace OrderLaws.Schemes
open FirstOrder FirstOrder.Language Diagram
open scoped Classical

variable {I : Type} {M : Type*} [LStar.Structure M]

def distinct (I : Type) [Finite I] : LStar.Formula I :=
  Formula.iInf fun x : I => Formula.iInf fun y : {y : I // y ≠ x} =>
    (Term.equal (L := LStar) (.var y.val) (.var x)).not

theorem distinct_iff [Finite I] (u : I → M) :
    (distinct I).Realize u ↔ Function.Injective u := by
  simp only [distinct,Formula.realize_iInf,Formula.realize_not,Formula.realize_equal]
  change (∀ x, ∀ y : {y : I // y ≠ x}, u y.val ≠ u x) ↔ Function.Injective u
  exact ⟨fun h x y e => by_contra fun ne => h y ⟨x,ne⟩ e,
    fun h _ y => h.ne y.property⟩

variable (Q : Diagram) (S : Set ℕ) [Finite ↥S] (n : ℕ)

def relations : LStar.Formula ↥S :=
  Formula.iInf fun t : TestOn ↥S n =>
    Transfer.literal (Q.yes (t.atTuple Subtype.val))
      (Relations.formula
        (show LStar.Relations _ from Predicate.tag t.1.1 ((prior_iff _ _).mp t.1.2).1)
        (Term.var ∘ t.2))

def equation (i : ℕ) (j : Fin i) (x y : I) : LStar.Formula I :=
  Term.equal (.func (Unary.op ⟨i,j⟩) (fun _ => .var x)) (.var y)

def equations (positive : Bool) : LStar.Formula ↥S :=
  Formula.iInf fun i : Fin n => Formula.iInf fun j : Fin i.val =>
    Formula.iInf fun x : ↥S => Formula.iInf fun y : ↥S =>
      if positive then
        if Q.f _ j x = y then equation i j x y else ⊤
      else
        if Q.f _ j x = y then ⊤ else (equation i j x y).not

/-- For n positive, this is Δ at level n−1. -/
def reduced : LStar.Formula ↥S :=
  distinct ↥S ⊓ (relations Q S n ⊓ equations Q S n true)

/-- The full diagram through level n. -/
def diagram : LStar.Formula ↥S :=
  reduced Q S (n+1) ⊓ equations Q S (n+1) false


theorem reduced_inj (u : ↥S → M) (h : (reduced Q S n).Realize u) :
    Function.Injective u :=
  (distinct_iff u).mp (Formula.realize_inf.mp h).1

theorem diagram_inj (u : ↥S → M) (h : (diagram Q S n).Realize u) :
    Function.Injective u :=
  reduced_inj Q S _ u (Formula.realize_inf.mp h).1

variable (D : Diagram)

theorem relations_iff :
    D.truth (relations Q S n) Subtype.val ↔ ∀ i < n, Q.Signs D S i := by
  let := D.expansion
  change (relations Q S n).Realize Subtype.val ↔ _
  simp only [relations, Formula.realize_iInf, Transfer.literal_iff]
  change (∀ t : TestOn ↥S n, D.yes (t.atTuple Subtype.val) ↔ Q.yes (t.atTuple Subtype.val)) ↔ _
  have ran : Set.range (Subtype.val : ↥S → ℕ) = S := by
    exact Set.ext fun x => ⟨by rintro ⟨a,rfl⟩; exact a.2,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  constructor
  · intro h i hi a hv hr hs
    obtain ⟨t,rfl⟩ := represents (u := (Subtype.val : ↥S → ℕ)) (n := n) (a := a)
      ⟨hv,hr.trans_lt hi,by rwa [ran]⟩
    exact (h t).symm
  · intro h t
    have ht := t.mem Subtype.val
    rw [ran] at ht
    exact (h _ ht.2.1 _ ht.1 rfl ht.2.2).symm

theorem equations_iff (b : Bool) :
    D.truth (equations Q S n b) Subtype.val ↔
    ∀ i < n, ∀ (j : Fin i) (x y : ↥S),
      if b then (Q.f i j x = y → D.f i j x = y)
      else (D.f i j x = y → Q.f i j x = y) := by
  let := D.expansion
  change (equations Q S n b).Realize Subtype.val ↔ _
  simp only [equations,Formula.realize_iInf]
  rw [Fin.forall_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  apply forall_congr'
  intro j
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  have eq : (equation i j x y).Realize Subtype.val ↔ D.f i j x = y := by
    rw [equation,Formula.realize_equal]; rfl
  cases b <;> by_cases h : Q.f i j x = y <;>
    simp [h,eq]

theorem reduced_iff :
    D.truth (reduced Q S n) Subtype.val ↔ ∀ i < n, Q.Trace D S i := by
  let := D.expansion
  change (reduced Q S n).Realize Subtype.val ↔ _
  rw [reduced, Formula.realize_inf, Formula.realize_inf, distinct_iff,
      and_iff_right Subtype.val_injective]
  change D.truth _ _ ∧ D.truth _ _ ↔ _
  rw [relations_iff,equations_iff]
  simp only [ite_true]
  constructor
  · rintro ⟨h,g⟩ i hi
    exact ⟨h i hi,fun j x hx hy => g i hi j ⟨x,hx⟩ ⟨_,hy⟩ rfl⟩
  · intro h
    refine ⟨fun i hi => (h i hi).1,?_⟩
    intro i hi j x y e
    exact ((h i hi).2 j x x.property (e.symm ▸ y.property)).trans e

theorem diagram_iff :
    D.truth (diagram Q S n) Subtype.val ↔ ∀ i ≤ n, Q.Alike D S i := by
  let := D.expansion
  change (diagram Q S n).Realize Subtype.val ↔ _
  rw [diagram,Formula.realize_inf]
  change D.truth _ _ ∧ D.truth _ _ ↔ _
  rw [reduced_iff,equations_iff]
  simp only [Bool.false_eq_true,ite_false,Nat.lt_succ_iff]
  constructor
  · rintro ⟨h,g⟩ i hi
    exact ⟨h i hi,fun a hv hr hs => ((h i hi).1 a hv hr hs).symm,
      fun j x hx hy => g i hi j ⟨x,hx⟩ ⟨_,hy⟩ rfl⟩
  · intro h
    refine ⟨fun i hi => (h i hi).1,?_⟩
    intro i hi j x y e
    exact ((h i hi).2.2 j x x.property (e.symm ▸ y.property)).trans e

theorem realized_reduced (p : Perm) :
    D.truth (reduced Q S n) (p ∘ Subtype.val) ↔ ∀ i < n, Q.Trace (D.pull p) S i :=
  (D.truth_pull p _ _).symm.trans (reduced_iff Q S n _)

theorem realized_diagram (p : Perm) :
    D.truth (diagram Q S n) (p ∘ Subtype.val) ↔ ∀ i ≤ n, Q.Alike (D.pull p) S i :=
  (D.truth_pull p _ _).symm.trans (diagram_iff Q S n _)

end OrderLaws.Schemes
end
end
