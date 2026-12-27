module
public import OrderLaws.Paste
public import OrderLaws.Margins

/-!
# The relation symbols

The only relation at level zero is the oriented edge. At level n > 0
the symbols compare the probability of a weakly increasing n-tuple with
the thresholds j/N(n), for j = 1,...,N(n).
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open Finset
open scoped Classical

abbrev Shape (k : ℕ) := Fin k → Fin k → Prop

structure Tag where
  level : ℕ
  ar : ℕ
  test : Shape ar → Prop
  t : ℝ
  lo : 0 ≤ t
  hi : t ≤ 1

def Tag.h (a : Tag) (r : Shape a.ar) := a.t - if a.test r then 1 else 0

theorem Tag.bd (a : Tag) (u : Shape a.ar) : |a.h u| ≤ 1 := by
  rw [Tag.h, abs_le]
  split <;> constructor <;> linarith [a.lo,a.hi]

theorem Tag.osc (a : Tag) (u v : Shape a.ar) : a.h u ≤ a.h v + 1 := by
  unfold Tag.h
  split <;> split <;> linarith

def edge : Tag := ⟨0,2,(fun r => r 0 1),4/5,by norm_num,by norm_num⟩

def increasing {n : ℕ} (r : Shape n) := ∀ i j, i < j → ¬r j i

def threshold {n : ℕ} (j : Fin (mesh n)) := ((j.val : ℝ) + 1) / (mesh n : ℝ)

def predicate (n : ℕ) (j : Fin (mesh n)) : Tag where
  level := n
  ar := n
  test := increasing
  t := threshold j
  lo := by unfold threshold; positivity
  hi := by
    apply (div_le_one (show (0:ℝ) < mesh n by exact_mod_cast mesh_pos n)).mpr
    exact_mod_cast j.isLt

def fresh (n : ℕ) : Finset Tag :=
  if n = 0 then {edge} else univ.image (predicate n)

def prior (n : ℕ) : Finset Tag := (range n).biUnion fresh

def Tag.valid (t : Tag) := t ∈ fresh t.level

theorem edge_valid : edge.valid := by
  change edge ∈ fresh 0
  simp [fresh]

theorem predicate_valid {n : ℕ} (hn : 0 < n) (j : Fin (mesh n)) :
    (predicate n j).valid := by
  change predicate n j ∈ fresh n
  rw [fresh,ite_eq_right hn.ne']
  exact mem_image_of_mem _ (mem_univ _)

theorem fresh_level {n : ℕ} {t : Tag} (ht : t ∈ fresh n) : t.level = n := by
  unfold fresh at ht
  split at ht
  · subst n; rw [mem_singleton] at ht; subst t; rfl
  · obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    rfl

theorem prior_iff (t : Tag) (n : ℕ) :
    t ∈ prior n ↔ t.valid ∧ t.level < n := by
  rw [prior,mem_biUnion]
  constructor
  · rintro ⟨i,hi,h⟩
    rw [← fresh_level h] at hi h
    exact ⟨h,mem_range.mp hi⟩
  · rintro ⟨h,h'⟩
    exact ⟨_,mem_range.mpr h',h⟩

end OrderLaws
end
end
