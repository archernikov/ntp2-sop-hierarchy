module
public import OrderLaws.ExtensionData

/-!
# The finite extension theorem

The new law is found by applying the projection bound to all old
applications that touch a new vertex. Later rules reduce to the base,
since all such applications have been paid for in full.
-/
@[expose] public section
noncomputable section
namespace OrderLaws.Diagram
open scoped Classical
variable {D Q E : Diagram} {B C : Set ℕ} {μ ν : Law World} {n : ℕ}

namespace Attachment
variable (e : Attachment D Q E B C n ν)
include e

theorem closed (hc : D.Closed B) : E.Closed (B ∪ C) := by
  intro i j x hx
  by_cases hb : x ∈ B
  · exact Or.inl (e.base.closed hc _ _ _ hb)
  · exact Or.inr (e.newVals i j x (hx.resolve_left hb) hb)

theorem rule_top (h : Q.Request C (B ∩ C) n) (same : Q.Alike D (B ∩ C) n) :
    E.Rule C n := by
  have inc : Q.Inc E C n := by
    intro x hx y hy hn
    by_cases hb : x ∈ B
    · have hy' := h.free n le_rfl x ⟨hb,hx⟩ y hy hn
      exact (e.base.alike n).1.inc x hb y hy'.1 (same.1.inc x ⟨hb,hx⟩ y hy' hn)
    · exact e.full x hx hb y hy hn.1
  apply pass_from (h.rules n le_rfl) e.similar inc
  intro T A ht ha free
  have sub : A ⊆ B := by
    intro x hx
    by_contra hxb
    apply ha.2
    intro y hy
    by_cases eq : x = y
    · exact eq ▸ hx
    · exact free x hx y hy (e.full x (ht (ha.1 hx)) hxb y (ht hy) eq)
  intro a hv hr hs
  exact (same.1.1 a hv hr (Set.subset_inter (hs.trans sub) (hs.trans (ha.1.trans ht)))).trans
    (e.base.1 n a hv hr (hs.trans sub))

theorem outside (law : ∀ a ∈ pool C n, ¬a.span ⊆ B →
    ν.ev (Q.cost a) ≤ Q.before a n + funds n - funds (n+1))
    (a : Atom) (ha : a.valid) (hn : ¬a.span ⊆ B) :
    ν.ev (E.cost a) ≤ E.before a (n+1) := by
  by_cases hh : a.rank < n ∧ a.span ⊆ C
  · have hs := (e.copied _ hh.1).1 a ha rfl hh.2
    apply E.pay_covered hh.1 (e.full.covers hh.2 hn)
    rw [← cost_eq hs,← before_eq (n := n) (fun i hi => (e.similar i hi).1) hh.2]
    exact law a ⟨ha,hh⟩ hn
  · exact (e.ord _ hn hh).trans (E.before_nonneg a (n+1))

theorem legal (h : Q.Request C (B ∩ C) n) (hc : D.Closed B)
    (hd : D.Legal B μ) (same : Q.Alike D (B ∩ C) n) (baseLaw : Obs.SameLaw B μ ν)
    (law : ∀ a ∈ pool C n, ¬a.span ⊆ B →
      ν.ev (Q.cost a) ≤ Q.before a n + funds n - funds (n+1)) : E.Legal (B ∪ C) ν := by
  have eb : E.Legal B ν := hd.copy (fun i => (e.base.alike i).weak) baseLaw
  have hp : E.Paid (B ∪ C) ν := by
    intro a ha _ i
    by_cases hs : a.span ⊆ B
    · exact eb.1 a ha hs i
    · exact E.paid_of_before (e.outside law a ha hs) i
  refine ⟨hp,?_⟩
  intro i
  rcases lt_or_ge n i with hi|hi
  · have sub : B ∪ (C \ B) = B ∪ C := Set.union_sdiff_self
    have small (a : Atom) (hv : a.valid) (hb : ¬a.span ⊆ B) :
        ν.ev (E.delta a i) ≤ 0 := by
      rw [ev_delta]
      exact sub_nonpos.mpr ((e.outside law a hv hb).trans (E.before_mono _ hi))
    have right : E.Rule (C \ B) i := by
      apply rule_of_le ((E.funded hp i).fresh.restrict
        (Set.sdiff_subset.trans Set.subset_union_right))
      intro a ha
      obtain ⟨x,hx⟩ := Atom.supported ha.1
      exact small a ha.1 (fun s => (ha.2.2 hx).2 (s hx))
    rw [← sub] at hp ⊢
    apply E.combine hp (eb.2 i) right ((e.base.closed hc).free i _)
    intro a ha hl
    left
    by_contra hb
    unfold Large at hl
    linarith [small a ha.1 hb,funds_pos i]
  · apply E.combine hp (eb.2 i) (C := C) _ ((e.base.closed hc).free i _)
    · intro a _ hl
      by_contra hm
      obtain ⟨hb,hc'⟩ := not_or.mp hm
      exact E.not_large ((e.ord a hb (fun hh => hc' hh.2)).trans (E.before_nonneg _ i)) hl
    · rcases hi.eq_or_lt with rfl|hi'
      · exact e.rule_top h same
      · exact (h.rules i hi'.le).copy fun j hj => e.similar _ (lt_of_le_of_lt hj hi')

end Attachment

/-- Extension over a closed base. Only the base needs to be closed
as a subset of the ambient set of vertex names. -/
theorem extend (h : Q.Request C (B ∩ C) n) (hc : D.Closed B) (hd : D.Viable B)
    (same : ∀ i ≤ n, Q.Alike D (B ∩ C) i) :
    ∃ E : Diagram, E.Extends D B ∧ E.Closed (B ∪ C) ∧ E.Viable (B ∪ C) ∧
      ∀ i < n, Q.Trace E C i := by
  obtain ⟨μ,hd⟩ := hd
  obtain ⟨ν,baseLaw,law⟩ := project h hd.1 (same n le_rfl).1.1
  obtain ⟨E,e⟩ := attachData h hc same ν
  exact ⟨E,e.base,e.closed hc,⟨ν,e.legal h hc hd (same n le_rfl) baseLaw law⟩,e.copied⟩

end OrderLaws.Diagram
end
end
