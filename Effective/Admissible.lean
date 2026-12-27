module
public import Effective.Conditions

/-!
# Deciding admissibility and relative closure
-/
@[expose] public section
namespace OrderLaws.Effective.Table
variable (T : Table)

def check (s l : List ℕ) (n : ℕ) : Bool :=
  if s.toFinset.card ≤ n ∧ l.toFinset.card < s.toFinset.card ∧ T.freeAt n l s then
    T.possible s l n
  else true

def rule (q : List ℕ) (n : ℕ) : Bool :=
  (choices q).all fun s => (choices s).all fun l => T.check s l n

def admissible (n : ℕ) : Bool := (List.range (n+1)).all (T.rule (List.range n))

def closed (n : ℕ) (l : List ℕ) : Bool :=
  (List.range (n+1)).all fun i => T.freeAt i l (List.range n)

theorem check_iff {s l : List ℕ} (sub : elements l ⊆ elements s) (n : ℕ) :
    T.check s l n = true ↔
      ((elements s).ncard ≤ n → elements l ⊂ elements s →
      T.diagram.FreeAt n (elements l) (elements s) →
      ∃ μ, T.bounds (elements s) (elements l) n μ) := by
  have e : elements l ⊂ elements s ↔ (elements l).ncard < (elements s).ncard := by
    refine ⟨fun h => Set.ncard_lt_ncard h (elements_finite s),fun lt => ⟨sub,?_⟩⟩
    intro f
    exact lt.not_ge (Set.ncard_le_ncard f (elements_finite l))
  rw [e, elements_size,elements_size,← freeAt_iff,← possible_iff _ sub,check]
  split <;> tauto

theorem rule_iff (q : List ℕ) (n : ℕ) :
    T.rule q n = true ↔ T.diagram.Rule (elements q) n := by
  simp only [rule,List.all_eq_true]
  constructor
  · intro h S A _ hs hn sub
    obtain ⟨s,hsq,rfl⟩ := choices_complete hs
    obtain ⟨l,hs',rfl⟩ := choices_complete sub.1
    exact (T.check_iff sub.1 n).mp (h _ hsq _ hs') hn sub
  · intro h s hs l hl
    exact (T.check_iff (choices_subset hl) n).mpr
      (h _ _ (elements_finite s) (choices_subset hs))

theorem admissible_iff (n : ℕ) :
    T.admissible n = true ↔ ∀ i ≤ n, T.diagram.Rule (domain n) i := by
  simp only [admissible, List.all_eq_true, List.mem_range, Nat.lt_succ_iff,rule_iff,domain]

theorem closed_iff (n : ℕ) (l : List ℕ) :
    T.closed n l = true ↔ ∀ i ≤ n, T.diagram.FreeAt i (elements l) (domain n) := by
  simp only [closed, List.all_eq_true, List.mem_range, Nat.lt_succ_iff,freeAt_iff,domain]

theorem request_iff {l : List ℕ} {n : ℕ} (h : elements l ⊆ domain n) :
    (T.admissible n && T.closed n l) = true ↔ T.diagram.Request (domain n) (elements l) n := by
  rw [Bool.and_eq_true,admissible_iff,closed_iff]
  exact ⟨fun a => ⟨elements_finite _,(size_domain n).le,h,a.1,a.2⟩,fun b => ⟨b.rules,b.free⟩⟩

end OrderLaws.Effective.Table
end
