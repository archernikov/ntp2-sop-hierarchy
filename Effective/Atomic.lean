module
public import Effective.Quantifier
public import Effective.Language

/-!
# Computing the truth of atomic formulas in a finite diagram
-/

@[expose] public section
namespace OrderLaws.Effective
open FirstOrder FirstOrder.Language Diagram

variable {r : ℕ}

abbrev Input (r : ℕ) := Indexed.Term (Empty ⊕ Fin r)

def addOp {k : ℕ} (f : Unary k) (g : Fin k → Fin r × Word) : Fin r × Word :=
  match f with
  | .op a => ((g 0).1,a :: (g 0).2)

def path : Input r → Fin r × Word
  | .var (.inl x) => x.elim
  | .var (.inr i) => (i,[])
  | .func f xs => addOp f (fun i => path (xs i))

def needed : Word → ℕ
  | [] => 0
  | a :: w => needed w + a.1 + 1

theorem word_bound (w : Word) : w ∈ words (needed w) (needed w) := by
  induction w with
  | nil => exact empty_word _ _
  | cons a w ih =>
    rw [needed]
    exact cons_word (by omega) (words_mono (by omega) (by omega) ih)

theorem path_correct (D : Diagram) (u : Fin r → ℕ) (t : Input r) :
    D.eval (u (path t).1) (path t).2 =
      D.value (Sum.elim Empty.elim u) (decode.onTerm t) := by
  induction t with
  | var x =>
    cases x with
    | inl x => exact x.elim
    | inr i => rfl
  | func f xs ih =>
    change Unary _ at f
    cases f with
    | op a => exact congrArg (D.f a.1 a.2) (ih 0)

def readTerm (T : Table) (u : Fin r → ℕ) (t : Input r) :=
  T.value (u (path t).1) (path t).2

theorem readTerm_iff {T : Table} {D : Diagram} {u : Fin r → ℕ} {k}
    (h : T.diagram.Near D k (Set.range u)) {t : Input r} (ht : needed (path t).2 ≤ k) :
    readTerm T u t = D.value (Sum.elim Empty.elim u) (decode.onTerm t) ∧
    readTerm T u t ∈ T.diagram.ball k k (Set.range u) := by
  have hw := words_mono ht ht (word_bound (path t).2)
  rw [readTerm,Table.value_eq]
  exact ⟨(h.terms _ ⟨_,rfl⟩ _ hw).symm.trans (path_correct D u t),_,⟨_,rfl⟩,_,hw,rfl⟩

def equal (a b : Input r) : Program r :=
  ⟨max (needed (path a).2) (needed (path b).2),
     fun T u => readTerm T u a == readTerm T u b⟩

theorem equal_correct (a b : Input r) :
    (equal a b).Correct (.equal (decode.onTerm a) (decode.onTerm b)) := by
  intro T D v _ h
  change (readTerm T v a == readTerm T v b) = true ↔ _
  rw [beq_iff_eq,sat_equal,(readTerm_iff h (t := a) (le_max_left ..)).1,
    (readTerm_iff h (t := b) (le_max_right ..)).1]

def relation (a : Rel) (ts : Fin a.arity → Input r) : Program r :=
  ⟨max (a.level + 1) (Finset.univ.sup fun i => needed (path (ts i)).2),
    fun T u => T.val ⟨a,readTerm T u ∘ ts⟩⟩

theorem rel_correct (a : Rel) (ts : Fin a.arity → Input r) :
    (relation a ts).Correct (.rel (symbol a) (decode.onTerm ∘ ts)) := by
  intro T D v _ h
  have e (i) := readTerm_iff h (t := ts i)
    (le_trans (Finset.le_sup (f := fun j => needed (path (ts j)).2) (Finset.mem_univ i))
      (le_max_right ..))
  let b : Fact ℕ := ⟨a,readTerm T v ∘ ts⟩
  have hs : b.atom.span ⊆ T.diagram.ball (relation a ts).depth (relation a ts).depth
      (Set.range v) := by
    rw [Fact.span]
    rintro _ ⟨i,rfl⟩
    exact (e i).2
  have lt : a.level < (relation a ts).depth := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left ..)
  change T.val b = true ↔ _
  rw [← Table.yes,h.signs _ lt _ b.valid b.rank hs]
  have be : b = ⟨a,fun i => D.value (Sum.elim Empty.elim v) (decode.onTerm (ts i))⟩ :=
    congrArg (Sigma.mk a) (funext fun i => (e i).1)
  rw [be]
  cases a <;> rfl

end OrderLaws.Effective
end
