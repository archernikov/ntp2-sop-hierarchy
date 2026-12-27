module
public import OrderLaws.Renaming

/-!
# Reassigning mixed signs

The two sides need to be closed only up to the specified level.
All later data on the first side are preserved.
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open scoped Classical

def signCost (p : Prop) (a : Atom) (o : World) := if p then a.pay o else -a.pay o

def ordinary (μ : Law World) (a : Atom) := μ.ev a.pay ≤ 0

theorem sign_ordinary (μ : Law World) (a : Atom) :
    μ.ev (signCost (ordinary μ a) a) ≤ 0 := by
  unfold signCost
  by_cases h : ordinary μ a
  · simpa only [h, ite_true] using (show μ.ev a.pay ≤ 0 from h)
  · simp only [h,ite_false,Law.ev_neg]
    exact neg_nonpos.mpr (le_of_not_ge h)

namespace Diagram
variable {D E : Diagram} {S A B C : Set ℕ} {μ : Law World} {n : ℕ} {a : Atom}

theorem EqualNames.from_f (h : ∀ j x, x ∈ S → D.f n j x = E.f n j x) :
    D.EqualNames E S n := by
  intro x hx y _
  simp only [names,h _ x hx]

theorem Rule.restrict (h : D.Rule S n) (h' : A ⊆ S) : D.Rule A n :=
  fun L R ho => h L R (ho.change (ho.sub.trans h'))

theorem agree_rules (h : D.Legal S μ) (hf : D.f = E.f)
    (ha : A ⊆ S) (hs : ∀ n, D.Signs E A n) (i : ℕ) : E.Rule A i :=
  ((h.2 i).restrict ha).copy fun j _ =>
    ⟨.from_f (by rw [hf]; intros; rfl),hs j⟩

theorem change_mixed (h : D.Legal (B ∪ C) μ)
    (hb : ∀ i ≤ n, D.FreeAt i B (B ∪ C)) (full : D.Full n B (B ∪ C))
    (hf : D.f = E.f)
    (hs : ∀ a : Atom, a.valid → a.span ⊆ B ∪ C → (a.rank < n ∧ Mixed a B C) ∨
      (D.yes a ↔ E.yes a))
    (cost : ∀ a ∈ pool (B ∪ C) n, Mixed a B C → μ.ev (E.cost a) ≤ funds n / 2) :
    E.Legal (B ∪ C) μ := by
  have ef (i : ℕ) : D.EqualNames E (B ∪ C) i :=
    .from_f (by rw [hf]; intros; rfl)
  have paid (a) (ha : a ∈ pool (B ∪ C) n) (hm : Mixed a B C) :
      μ.ev (E.cost a) ≤ E.before a (n+1) := by
    apply E.pay_covered ha.2.1 ((ef n).inc.covers ha.2.2 (full.covers ha.2.2 hm.1))
    linarith [cost a ha hm,E.before_nonneg a n,funds_pos n]
  have hp : E.Paid (B ∪ C) μ := by
    intro a ha sub i
    rcases hs a ha sub with he|he
    · exact E.paid_of_before (paid a ⟨ha,he.1,sub⟩ he.2) i
    · rw [← cost_eq he,limitAt,← before_eq (n := i) (fun j _ => ef j) sub]
      exact h.1 a ha sub i
  refine ⟨hp,?_⟩
  intro i
  by_cases hi : i ≤ n
  · apply E.combine hp (B := B) (C := C)
    · apply agree_rules h hf Set.subset_union_left _ i
      intro k a ha _ sub
      exact (hs a ha (sub.trans Set.subset_union_left)).resolve_left fun he => he.2.1 sub
    · apply agree_rules h hf Set.subset_union_right _ i
      intro k a ha _ sub
      exact (hs a ha (sub.trans Set.subset_union_right)).resolve_left fun he => he.2.2 sub
    · exact fun x hx y hy he =>
        hb i hi x hx y hy ((ef i x (Or.inl hx) y hy).mpr he)
    · intro a ha hl
      by_contra hm
      have hm' : Mixed a B C := not_or.mp hm
      have hc := cost a ⟨ha.1,lt_of_lt_of_le ha.2.1 hi,ha.2.2⟩ hm'
      rw [Large,ev_delta] at hl
      linarith [funds_anti hi,E.before_nonneg a i]
  · apply E.check hp
    intro L A ho ne act hl
    apply pass_from (h.2 i) ho ne act (ef i).inc
    · intro a ha
      have hh := ho.1 a ha
      rcases hs a hh.1 hh.2.2 with he|he
      · exact (E.small_later (paid a ⟨hh.1,he.1,hh.2.2⟩ he.2)
          (show n+1 ≤ i by omega) (hl a ha)).elim
      · ext
        simp only [delta,cost_eq he,before_eq (n := i) (fun j _ => ef j) hh.2.2]
    · intro p hv hr sub
      exact ((hs p hv (sub.trans (Set.inter_subset_right.trans ho.sub))).resolve_left
        fun he => hi (hr ▸ he.1.le)).mp

/-- Finite perturbation. The signs in `q` include the unchanged ones. -/
theorem perturb (h : D.Legal (B ∪ C) μ) (hs : (B ∪ C).Finite)
    (hn : (B ∪ C).ncard ≤ n) (hb : ∀ i ≤ n, D.FreeAt i B (B ∪ C))
    (q : Atom → Prop) (cost : ∀ a ∈ pool (B ∪ C) n, Mixed a B C →
      μ.ev (signCost (q a) a) ≤ funds n / 2) :
    ∃ E : Diagram, E.Legal (B ∪ C) μ ∧
      (∀ i j x, i ≠ n ∨ x ∈ B → E.f i j x = D.f i j x) ∧
      (∀ a : Atom, E.yes a ↔ if a.rank < n ∧ Mixed a B C then q a else D.yes a) := by
  obtain ⟨F,fy,full,inc,keep,_⟩ := D.fill B hs hn
  have hF : F.Legal (B ∪ C) μ :=
    h.grow inc (fun _ _ _ _ _ => by rw [fy])
  have free (i) (hi : i ≤ n) : F.FreeAt i B (B ∪ C) := by
    rintro x hx y hy ⟨ne,j,e⟩
    exact hb i hi x hx y hy ⟨ne,j,(keep i j x (Or.inr hx)).symm.trans e⟩
  let E : Diagram := ⟨F.f,fun a => if a.rank < n ∧ Mixed a B C then q a else D.yes a⟩
  refine ⟨E,?_,keep,fun _ => Iff.rfl⟩
  apply change_mixed (E := E) hF free full rfl
  · intro a _ _
    by_cases he : a.rank < n ∧ Mixed a B C
    · exact Or.inl he
    · right
      simp [E,he,fy]
  · intro a ha hm
    have eq : E.yes a = q a := ite_eq_left ⟨ha.2.1,hm⟩
    have e : E.cost a = signCost (q a) a := by ext; simp only [Diagram.cost,eq,signCost]
    rw [e]
    exact cost a ha hm

end Diagram
end OrderLaws
end
end
