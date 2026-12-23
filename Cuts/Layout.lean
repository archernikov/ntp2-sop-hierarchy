module
public import Cuts.Transport

/-!
The layout for the insertion construction. L is the fixed left block,
M contains a rational sequence of central blocks, V is one of them.
The positions for new pairs lie to the right, in reverse order of
stage number.
-/
namespace SimplicityViaCuts
@[expose] public section
namespace Layout

noncomputable section
def L : ℚ := slot (0 : ℕ) (0 : ℚ)
def M (i : ℚ) : ℚ := slot (1 : ℕ) i
def V : ℚ := M 0
def right (n : ℕ) := slot (2 : ℕ) (-(place ℕ n))
def E (i : ℕ) := right (2*i+1)
def F (i : ℕ) := right (2*i)

theorem before (i : ℚ) : L < M i := slot_early (by decide : (0 : ℕ) < 1)
theorem middle : StrictMono M := slot_mono _
theorem after (i : ℚ) (n : ℕ) : M i < right n := slot_early (by decide : (1 : ℕ) < 2)
theorem reverse {i j : ℕ} (h : i < j) : right j < right i :=
  (slot_mono (2 : ℕ)) (neg_lt_neg ((place ℕ).strictMono h))
theorem ef (i : ℕ) : E i < F i := reverse (by omega)
theorem fe {i j : ℕ} (h : i < j) : F j < E i := reverse (by omega)

def low (i : ℚ) : ℚ → ℚ := slot i ∘ slot (0 : ℕ)
def high (i : ℚ) : ℚ → ℚ := slot i ∘ slot (1 : ℕ)

theorem three {i j k : ℚ} (hij : i < j) (hjk : j < k) :
    Three (slot (J := ℚ) i) (slot j) (slot k) :=
  ⟨slot_mono _,slot_mono _,slot_mono _,fun _ _ => slot_early hij,fun _ _ => slot_early hjk⟩

theorem split_last {i j : ℚ} (h : i < j) :
    Three (slot (J := ℚ) i) (low j) (high j) :=
  ⟨slot_mono _,(slot_mono _).comp (slot_mono _),(slot_mono _).comp (slot_mono _),
    fun _ _ => slot_early h,fun _ _ => slot_mono j (slot_early (by decide : (0 : ℕ) < 1))⟩

theorem split_first {i j : ℚ} (h : i < j) :
    Three (low i) (high i) (slot (J := ℚ) j) :=
  ⟨(slot_mono _).comp (slot_mono _),(slot_mono _).comp (slot_mono _),slot_mono _,
    fun _ _ => slot_mono i (slot_early (by decide : (0 : ℕ) < 1)),fun _ _ => slot_early h⟩

end
end Layout

variable {X : Type} {R : X → X → Prop} {s : Data R}
open Layout

/-- A sequence of rational blocks is indiscernible over A. -/
def BlockInd (R : X → X → Prop) (A : Set X) (c : ℚ → ℚ → X) :=
  ∀ {I : Type} (f g : I → ℚ), Shape f g →
    Same R A (Function.uncurry (c ∘ f)) (Function.uncurry (c ∘ g))

noncomputable def exterior (s : Data R) : Set X :=
  s.A ∪ Set.range (s.c ∘ (fun i : {t : ℚ // t = L ∨ ∃ n, t = right n} × ℚ =>
    slot i.1.val i.2))

theorem exterior_count (s : Data R) : (exterior s).Countable :=
  s.count.union (Set.countable_range _)

theorem exterior_left (s : Data R) (i : ℚ) : s.block L i ∈ exterior s :=
  .inr ⟨(⟨L,.inl rfl⟩,i),rfl⟩

theorem exterior_right (s : Data R) (n : ℕ) (i : ℚ) : s.block (right n) i ∈ exterior s :=
  .inr ⟨(⟨right n,.inr ⟨n,rfl⟩⟩,i),rfl⟩

theorem exterior_sub (s : Data R) : s.A ⊆ exterior s := Set.subset_union_left

theorem middle_ind (s : Data R) : BlockInd R (exterior s) (s.block ∘ M) := by
  intro I f g h
  have hh : Shape (M ∘ f) (M ∘ g) := fun i j =>
    middle.lt_iff_lt.trans ((h i j).trans middle.lt_iff_lt.symm)
  refine Ind.adjoin s.ind hh.blocks
    (fun i : {t : ℚ // t = L ∨ ∃ n, t = right n} × ℚ => slot i.1.val i.2) ?_
  rintro ⟨i,a⟩ ⟨⟨t,ht⟩,b⟩
  rcases ht with rfl|⟨n,rfl⟩
  · have hx : slot L b < slot (M (f i)) a := slot_early (before _)
    have hy : slot L b < slot (M (g i)) a := slot_early (before _)
    exact ⟨iff_of_false hx.not_gt hy.not_gt,iff_of_true hx hy⟩
  · have hx : slot (M (f i)) a < slot (right n) b := slot_early (after _ _)
    have hy : slot (M (g i)) a < slot (right n) b := slot_early (after _ _)
    exact ⟨iff_of_true hx hy,iff_of_false hx.not_gt hy.not_gt⟩

end
end SimplicityViaCuts
