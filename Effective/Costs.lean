module
public import Effective.Tables
public import Effective.Orders
public import Mathlib.Data.Rat.BigOperators

/-!
# Computing the coefficients of the universal inequalities

The recursive mesh is integral. All thresholds, error bounds and
coefficients of the linear constraints can be computed in ℚ.
-/
@[expose] public section
namespace OrderLaws.Effective

def eps : ℕ → ℚ
  | 0 => 1/100
  | n+1 => 1/(4 * (mesh n : ℚ))

def margin (n k : ℕ) := eps n ^ (4^k : ℕ)

@[simp] theorem cast_eps (n) : (eps n : ℝ) = funds n := by
  cases n <;> simp [eps,funds]

@[simp] theorem cast_margin (n k) : (margin n k : ℝ) = gap (funds n) k := by
  simp [margin,gap]

def sorted {n : ℕ} (r : Rank) (v : Fin n → ℕ) :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    decide (i < j → ¬ precedes r (v j) (v i))

theorem sorted_iff {n} (r : Rank) (v : Fin n → ℕ) :
    sorted r v = true ↔ ∀ i j, i < j → ¬ precedes r (v j) (v i) := by
  simp only [sorted,List.all_eq_true,List.mem_finRange,true_implies,decide_eq_true_eq]

def excess : Fact ℕ → Rank → ℚ
  | ⟨.edge,v⟩, r =>
    4/5 - if precedes r (v (0 : Fin 2)) (v (1 : Fin 2)) then 1 else 0
  | ⟨.compare n j,v⟩, r =>
    ((j.val : ℚ) + 1) / (mesh (n+1) : ℚ) -
      if sorted r v then 1 else 0

private theorem sameTest {p q : Prop} {d : Decidable p} {e : Decidable q} {a b : ℝ}
    (h : p ↔ q) : @ite ℝ p d a b = @ite ℝ q e a b := by
  obtain rfl := propext h
  rw [Subsingleton.elim d e]

theorem cast_excess (a : Fact ℕ) (r : Rank) :
    (excess a r : ℝ) = a.atom.pay (order r) := by
  rcases a with ⟨(_|⟨n,j⟩),v⟩
  · simp [excess, Fact.atom, Atom.pay, Tag.h, Rel.tag, edge, Atom.pattern,
      order, apply_ite Rat.cast]
    exact sameTest Iff.rfl
  · simp [excess, Fact.atom, Atom.pay, Tag.h, Rel.tag, predicate, threshold,
      Atom.pattern, order, increasing, apply_ite Rat.cast, sorted_iff]
    exact sameTest Iff.rfl

def contained (a : Fact ℕ) (l : List ℕ) : Bool :=
  a.args.all fun x => decide (x ∈ l)

theorem contained_iff (a : Fact ℕ) (l) :
    contained a l = true ↔ a.atom.span ⊆ elements l := by
  simp [contained,Set.subset_def,elements]

namespace Table
variable (T : Table) (a : Fact ℕ)

def cost (r : Rank) : ℚ := if T.val a then excess a r else -excess a r

def covers (i : ℕ) : Bool :=
  a.args.any fun x => a.args.all fun y =>
    decide (x = y ∨ ∃ j : Fin i, T.fn (⟨i,j⟩,x) = y)

def credit (i : ℕ) : ℚ :=
  if a.1.level < i ∧ T.covers a i then eps i - eps (i+1) else 0

def before (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, T.credit a i

theorem cast_cost (r : Rank) : (T.cost a r : ℝ) = T.diagram.cost a.atom (order r) := by
  simp [cost,Diagram.cost,apply_ite Rat.cast,cast_excess,Table.yes]

theorem covers_iff (i) : T.covers a i = true ↔ T.diagram.covers i a.atom := by
  simp only [covers,List.any_eq_true,List.all_eq_true,decide_eq_true_eq,Fact.mem_args]
  constructor
  · rintro ⟨x,hx,h⟩
    exact ⟨x,hx,fun y hy ne => ⟨ne,(h y hy).resolve_left ne⟩⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨x,hx, fun y hy => or_iff_not_imp_left.mpr (fun ne => (h y hy ne).2)⟩

theorem cast_credit (i) : (T.credit a i : ℝ) = T.diagram.credit a.atom i := by
  simp [credit,Diagram.credit,apply_ite Rat.cast]
  exact sameTest (and_congr (by rw [Fact.rank]) (T.covers_iff a i))

theorem cast_before (n) : (T.before a n : ℝ) = T.diagram.before a.atom n := by
  simp [before,Diagram.before,Rat.cast_sum,cast_credit]

def freeAt (i : ℕ) (A S : List ℕ) : Bool :=
  A.all fun x => (List.finRange i).all fun j =>
    decide (T.fn (⟨i,j⟩,x) ∈ S → T.fn (⟨i,j⟩,x) ∈ A)

theorem freeAt_iff (i A S) :
    T.freeAt i A S = true ↔ T.diagram.FreeAt i (elements A) (elements S) := by
  simp only [freeAt,List.all_eq_true,decide_eq_true_eq,List.mem_finRange,true_implies]
  constructor
  · rintro h x hx y hy ⟨_,j,rfl⟩
    exact h x hx j hy
  · intro h x hx j hy
    by_cases eq : x = T.diagram.f i j x
    · exact mem_elements.mp (show T.diagram.f i j x ∈ elements A from eq ▸ hx)
    · exact h x hx _ hy ⟨eq,j,rfl⟩

end Table
end OrderLaws.Effective
end
