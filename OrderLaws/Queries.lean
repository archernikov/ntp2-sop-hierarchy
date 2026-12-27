module
public import OrderLaws.Theory
public import OrderLaws.Profiles
public import Mathlib.ModelTheory.Complexity

/-!
# The finite list of atomic formulas used in elimination

For a bound k and a finite variable set, use the equalities among the
unary terms of depth at most k in symbols below k, and the applications of
all predicates below k to those terms.
-/
@[expose] public section
noncomputable section
namespace OrderLaws.QE
open FirstOrder FirstOrder.Language Diagram
open scoped Classical

variable {α : Type} {k : ℕ} {D E : Diagram} {u v : α → ℕ}

abbrev Positions (α : Type) (k : ℕ) := α × Words k k
abbrev Query (α : Type) (k : ℕ) :=
  (Positions α k × Positions α k) ⊕ TestOn (Positions α k) k

def term (a : α) : Word → LStar.Term α
  | [] => .var a
  | b :: w => .func (Unary.op b) (fun _ => term a w)

theorem value_term (D : Diagram) (u : α → ℕ) (a : α) (w : Word) :
    D.value u (term a w) = D.eval (u a) w := by
  induction w with
  | nil => rfl
  | cons b w ih => exact congrArg (D.f b.1 b.2) ih

def expr (a : Positions α k) := term a.1 a.2.val

def atom : Query α k → LStar.Formula α
  | .inl (a,b) => Term.equal (expr a) (expr b)
  | .inr t => Relations.formula
      (show LStar.Relations _ from Predicate.tag t.1.1 ((prior_iff _ _).mp t.1.2).1)
      (expr ∘ t.2)

theorem atomic (a : Query α k) : (atom a).IsAtomic := by
  rcases a with ⟨a,b⟩|t
  · exact BoundedFormula.IsAtomic.equal _ _
  · exact BoundedFormula.IsAtomic.rel _ _

def answers (D : Diagram) (u : α → ℕ) (k : ℕ) : Query α k → Prop
  | .inl (i,j) => D.terms k k u i = D.terms k k u j
  | .inr t => D.yes (t.atTuple (D.terms k k u))

theorem atom_iff (i : Query α k) : D.truth (atom i) u ↔ answers D u k i := by
  let := D.expansion
  change (atom i).Realize u ↔ _
  rcases i with ⟨a,b⟩|t
  · rw [atom,Formula.realize_equal]
    change D.value u (expr a) = D.value u (expr b) ↔ _
    rw [expr,expr,value_term,value_term]
    rfl
  · rw [atom,Formula.realize_rel]
    change D.yes ⟨t.1.1, fun j => D.value u (expr (t.2 j))⟩ ↔ _
    simp only [expr,value_term]
    rfl

theorem align [Finite α] (e : answers D u k = answers E v k) :
    ∃ p : Perm, p ∘ u = v ∧ D.Near (E.pull p) k (Set.range u) := by
  have eq : Eqs (D.terms k k u) = Eqs (E.terms k k v) :=
    funext fun i => funext fun j => congrFun e (.inl (i,j))
  obtain ⟨p,hp⟩ := Eqs.align eq
  have hu : p ∘ u = v := funext fun a => hp ⟨a,⟨[],empty_word k k⟩⟩
  refine ⟨p,hu,?_,?_⟩
  · rintro _ ⟨a,rfl⟩ w hw
    apply p.injective
    rw [pull_eval,show p (u a) = v a from congrFun hu a]
    exact (hp ⟨a,⟨w,hw⟩⟩).symm
  · intro i hi a hv hr hs
    rw [← term_range] at hs
    obtain ⟨t,rfl⟩ := represents (a := a) (n := k) (u := D.terms k k u)
      ⟨hv,hr.trans_lt hi,hs⟩
    change _ ↔ E.yes ((t.atTuple _).go p)
    rw [t.go hp]
    exact Iff.of_eq (congrFun e (.inr t))

theorem determined [Finite α] {φ : LStar.Formula α} (h : LocalAt φ k)
    (hd : D.Rich) (he : E.Rich) (e : answers D u k = answers E v k) :
    D.truth φ u ↔ E.truth φ v := by
  obtain ⟨p,hp,near⟩ := align e
  rw [← hp,← truth_pull]
  let w : Fin 0 → ℕ := default
  have sub : Set.range u ∪ Set.range w ⊆ Set.range u := by
    rintro x (hx|⟨i,_⟩)
    · exact hx
    · exact Fin.elim0 i
  have b := h D _ hd (he.pull p) u w (near.mono le_rfl sub)
  unfold sat at b
  unfold truth Formula.Realize
  convert b using 2

end OrderLaws.QE
end
end
