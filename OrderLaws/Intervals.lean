module
public import OrderLaws.Graph

/-! # A tree of separated open intervals with rational endpoints -/
@[expose] public section
noncomputable section
namespace OrderLaws

structure Interval where
  lo : ℚ
  hi : ℚ
  lt : lo < hi

namespace Interval

def seq (I : Interval) : ℕ → ℚ
  | 0 => I.lo
  | n+1 => (I.seq n + I.hi)/2

theorem below (I : Interval) (n : ℕ) : I.seq n < I.hi := by
  induction n with
  | zero => exact I.lt
  | succ n ih => rw [seq]; linarith

theorem strict (I : Interval) : StrictMono I.seq := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [seq]
  linarith [I.below n]

def child (I : Interval) (n : ℕ) : Interval :=
  ⟨I.seq (2*n+1),I.seq (2*n+2),I.strict (by omega)⟩

theorem left (I : Interval) (n : ℕ) : I.lo < (I.child n).lo :=
  I.strict (show 0 < 2*n+1 by omega)

theorem right (I : Interval) (n : ℕ) : (I.child n).hi < I.hi := I.below _

theorem separated (I : Interval) {m n : ℕ} (h : m < n) :
    (I.child m).hi < (I.child n).lo := I.strict (show 2*m+2 < 2*n+1 by omega)

def node (s : List ℕ) := s.foldl child ⟨0,1,by norm_num⟩

theorem down (s : List ℕ) (i : ℕ) : node (s ++ [i]) = (node s).child i := by
  simp [node]

theorem nested {s t : List ℕ} (h : t <+: s) :
    (node t).lo ≤ (node s).lo ∧ (node s).hi ≤ (node t).hi := by
  obtain ⟨l,rfl⟩ := h
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l i ih =>
    rw [← List.append_assoc,down]
    exact ⟨ih.1.trans ((node _).left i).le,((node _).right i).le.trans ih.2⟩

theorem inside (s : List ℕ) :
    ∃ a : ℚ, ∀ t, t <+: s → (node t).lo < a ∧ a < (node t).hi := by
  refine ⟨(node s).seq 1,?_⟩
  intro t ht
  have h := nested ht
  exact ⟨h.1.trans_lt ((node s).strict (show 0 < 1 by decide)),((node s).below _).trans_le h.2⟩

end Interval
end OrderLaws
end
end
