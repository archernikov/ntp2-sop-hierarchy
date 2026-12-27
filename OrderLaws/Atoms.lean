module
public import OrderLaws.Palette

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
  let J := Σ t : ↥(supply n).prior, Fin t.1.ar → ↥S
  let f : J → Atom := fun i => ⟨i.1, fun j => (i.2 j).1⟩
  apply (Set.finite_range f).subset
  intro a ha
  have ht := (prior_iff a.tag n).mpr ⟨ha.1,ha.2.1⟩
  exact ⟨⟨⟨a.tag,ht⟩, fun j => ⟨a.arg j,ha.2.2 (a.val_mem j)⟩⟩,rfl⟩

theorem cap_pool {S : Set ℕ} (hS : S.Finite) {n : ℕ} (h : S.ncard ≤ n)
    {L : Finset Atom} (hL : ∀ a ∈ L, a ∈ pool S n) : L.card ≤ (level n).M := by
  classical
  let := hS.fintype
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ↥S) (β := Fin n)
    (by rw [card_set, Fintype.card_fin]; exact h)
  let J := Σ t : ↥(supply n).prior, Fin t.1.ar → Fin n
  let f (i : ↥L) : J :=
    ⟨⟨i.1.tag,(prior_iff i.1.tag n).mpr ⟨(hL _ i.2).1,(hL _ i.2).2.1⟩⟩,
     fun j => e ⟨i.1.arg j,(hL _ i.2).2.2 (i.1.val_mem j)⟩⟩
  have hinj : Function.Injective f := by
    rintro ⟨⟨a,x⟩,hx⟩ ⟨⟨b,y⟩,hy⟩ he
    have ht : a = b := congrArg (fun j : J => j.1.val) he
    subst b
    have hxy := eq_of_heq (Sigma.mk.inj_iff.mp he).2
    have eq : x = y := by
      ext i
      exact congrArg Subtype.val (e.injective (congrFun hxy i))
    subst y
    rfl
  have b := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card (α := ↥L),Fintype.card_coe] at b
  exact b

def unionSpan (L : Finset Atom) : Set ℕ := {x | ∃ a ∈ L, x ∈ a.span}

theorem unionSpan_finite (L : Finset Atom) : (unionSpan L).Finite := by
  have eq : unionSpan L = ⋃ a ∈ L, a.span := by ext; simp [unionSpan]
  rw [eq]
  exact L.finite_toSet.biUnion fun a _ => a.finite

theorem unionSpan_mono {K L : Finset Atom} (h : K ⊆ L) : unionSpan K ⊆ unionSpan L := by
  rintro x ⟨a,ha,hx⟩
  exact ⟨a,h ha,hx⟩

theorem span_le {L : Finset Atom} {a : Atom} (h : a ∈ L) : a.span ⊆ unionSpan L :=
  fun _ hx => ⟨a,h,hx⟩

/-- Any bounded local statistic has a single lower approximant at this
level, with support contained in the set it reads. -/
theorem approximate {A : Set ℕ} (hA : A.Finite) {n : ℕ} (hn : 0 < n) (hk : A.ncard ≤ n)
    {f : World → ℝ} (hl : Obs.Local A f) (hb : ∀ o, |f o| ≤ 1) :
    ∃ p : Atom, p.valid ∧ p.rank = n ∧ p.span ⊆ A ∧
      ∀ o, p.pay o ≤ f o ∧ f o ≤ p.pay o + funds (n+1) := by
  classical
  let := hA.fintype
  let e := (Fintype.equivFinOfCardEq (card_set (S := A))).symm
  let t : Fin A.ncard → ℕ := fun i => (e i).val
  let q (o : World) : Shape A.ncard := fun i j => o.lt (t i) (t j)
  have same {r s : World} (h : q r = q s) : f r = f s := by
    apply hl
    intro i hi j hj
    obtain ⟨a,ha⟩ := e.surjective ⟨i,hi⟩
    obtain ⟨b,hb'⟩ := e.surjective ⟨j,hj⟩
    have he : r.lt (t a) (t b) = s.lt (t a) (t b) := congrFun (congrFun h a) b
    simpa only [t,ha,hb',eq_iff_iff] using he
  let g (x : Shape A.ncard) := if h : ∃ o, q o = x then f h.choose else 0
  have bg (x) : |g x| ≤ 1 := by unfold g; split; exact hb _; norm_num
  have ge (o) : g (q o) = f o := by
    have ho : ∃ o', q o' = q o := ⟨o,rfl⟩
    unfold g
    rw [dite_eq_left ho]
    exact same ho.choose_spec
  obtain ⟨h,b,ht,hh⟩ := (supply n).approx n hn hk g bg
  refine ⟨⟨⟨n,A.ncard,h,b⟩,t⟩,ht,rfl,?_,?_⟩
  · rintro x ⟨i,rfl⟩
    exact (e i).property
  · intro o
    have a := hh (q o)
    rw [ge] at a
    exact a

end OrderLaws
end
end
