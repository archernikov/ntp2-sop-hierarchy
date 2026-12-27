module
public import Effective.Feasibility
public import Effective.Enumeration

/-!
# Enumerating the possible orders

A rank function with ties broken by the usual order determines a linear
order. On a given finite set every order arises in this way. All laws on
orders can therefore be replaced in a finite test by laws on rank functions.
-/
@[expose] public section
namespace OrderLaws.Effective
open FiniteTest

abbrev Rank := ℕ → ℕ

def precedes (r : Rank) (x y : ℕ) := r x < r y ∨ (r x = r y ∧ x < y)

instance (r : Rank) (x y : ℕ) : Decidable (precedes r x y) := by
  unfold precedes
  infer_instance

def order (r : Rank) : World where
  lt := precedes r
  irr _ := by unfold precedes; omega
  tr := by unfold precedes; intros; omega
  tot := by unfold precedes; intros; omega

def rankings (l : List ℕ) := maps l (List.range (l.toFinset.card+1)) 0

theorem covers_orders (l : List ℕ) (w : World) :
    ∃ r ∈ rankings l, Obs.same (elements l) (order r) w := by
  let S := elements l
  let t (x : ℕ) := {z ∈ S | w.lt z x}
  have sub (x) : t x ⊆ S := fun _ h => h.1
  have hf := elements_finite l
  have h (x) : (t x).ncard ≤ l.toFinset.card :=
    (Set.ncard_le_ncard (sub x) hf).trans_eq (elements_size l)
  obtain ⟨r,hr,eq⟩ := maps_complete l (List.range (l.toFinset.card+1)) 0
    (fun x => (t x).ncard) (fun x _ => List.mem_range.mpr (Nat.lt_succ_of_le (h x)))
  have strict (x) (hx : x ∈ S) (y) (hy : y ∈ S) (hxy : w.lt x y) : r x < r y := by
    rw [eq x hx,eq y hy]
    refine Set.ncard_lt_ncard ⟨?_,?_⟩ (hf.subset (sub _))
    · exact fun z hz => ⟨hz.1,w.tr hz.2 hxy⟩
    · exact fun hi => w.irr x (hi (show x ∈ t y from ⟨hx,hxy⟩)).2
  refine ⟨r,hr,?_⟩
  intro x hx y hy
  constructor
  · intro hxy
    rcases w.tot (show x ≠ y by rintro rfl; exact (order r).irr x hxy) with h|h
    · exact h
    · have e := strict y hy x hx h
      change r x < r y ∨ (r x = r y ∧ x < y) at hxy
      omega
  · exact fun h => Or.inl (strict x hx y hy h)

noncomputable section
open scoped Classical

theorem supported_law (l : List ℕ) (μ : Law World) :
    ∃ ν : Law Rank, Supported ν (rankings l) ∧ Obs.SameLaw (elements l) μ (ν.map order) := by
  choose f hf e using covers_orders l
  refine ⟨μ.map f,?_,?_⟩
  · intro a b eq
    exact congrArg μ.ev (funext (fun w => eq _ (hf w)))
  · intro a ha
    exact congrArg μ.ev (funext (fun w => ha (e w)))

end
end OrderLaws.Effective
end
