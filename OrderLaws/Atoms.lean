module
public import OrderLaws.Palette
public import Mathlib.Data.Set.Finite.Range

/-!
# Finite scopes, label applications and local payoffs

The common set of possible vertex names is the natural numbers. A
tuple may have repetitions. Patterns then record ties.
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open Finset
abbrev World := Arrangement ℕ
abbrev Obs := Arrangement.view ℕ

structure Atom where
  tag : Tag
  arg : Fin tag.ar → ℕ

namespace Atom

abbrev rank (a : Atom) := a.tag.level
abbrev valid (a : Atom) := a.tag.valid
def span (a : Atom) : Set ℕ := Set.range a.arg

def pattern (a : Atom) (o : World) : Shape a.tag.ar :=
  fun i j => o.lt (a.arg i) (a.arg j)
def pay (a : Atom) (o : World) := a.tag.h (a.pattern o)

theorem finite (a : Atom) : a.span.Finite := Set.finite_range _

theorem val_mem (a : Atom) (i : Fin a.tag.ar) : a.arg i ∈ a.span := ⟨i,rfl⟩

open scoped Classical in
theorem supported {a : Atom} (h : a.valid) : a.span.Nonempty := by
  have hr : 0 < a.tag.ar := by
    change a.tag ∈ fresh a.tag.level at h
    unfold fresh at h
    split at h
    · rw [mem_singleton] at h
      rw [h]
      exact Nat.zero_lt_succ _
    next hn =>
      obtain ⟨j,_,e⟩ := mem_image.mp h
      rw [← e]
      exact Nat.pos_of_ne_zero hn
  exact ⟨_,a.val_mem ⟨0,hr⟩⟩

theorem bd (a : Atom) (o : World) : |a.pay o| ≤ 1 := a.tag.bd _

theorem local_pay (a : Atom) : Obs.Local a.span a.pay := by
  intro r s h
  apply congrArg a.tag.h
  exact funext fun i => funext fun j => propext (h _ (a.val_mem i) _ (a.val_mem j))

def atPair (x y : ℕ) : Atom := ⟨edge,fun i => if i.val = 0 then x else y⟩

theorem pair_span (x y : ℕ) : (atPair x y).span = {x,y} := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    simp only [atPair,Set.mem_insert_iff,Set.mem_singleton_iff]
    split <;> simp
  · rintro (rfl|h)
    · exact ⟨(0 : Fin 2),rfl⟩
    · exact ⟨(1 : Fin 2), (Set.mem_singleton_iff.mp h).symm⟩

open scoped Classical in
theorem pair_pay (x y : ℕ) (r : World) :
    (atPair x y).pay r = 4/5 - if r.lt x y then 1 else 0 := by rfl

end Atom

theorem card_set {S : Set ℕ} [Fintype ↥S] :
    Fintype.card ↥S = S.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

def pool (S : Set ℕ) (n : ℕ) : Set Atom :=
  {a | a.valid ∧ a.rank < n ∧ a.span ⊆ S}

theorem finite_pool {S : Set ℕ} (hS : S.Finite) (n : ℕ) : (pool S n).Finite := by
  let := hS.fintype
  let J := Σ t : ↥(prior n), Fin t.1.ar → ↥S
  let f : J → Atom := fun i => ⟨i.1, fun j => (i.2 j).1⟩
  apply (Set.finite_range f).subset
  intro a ha
  have ht := (prior_iff a.tag n).mpr ⟨ha.1,ha.2.1⟩
  exact ⟨⟨⟨a.tag,ht⟩, fun j => ⟨a.arg j,ha.2.2 (a.val_mem j)⟩⟩,rfl⟩

end OrderLaws
end
end
