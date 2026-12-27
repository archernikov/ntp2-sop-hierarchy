module
public import OrderLaws.LocalFormulas

/-!
# Finite margins suffice for extension

The quantity at level n+1 bounds all earlier levels as well. This module
uses the fact that an active list of old *light* atoms never has to be
checked. In particular a light mixed atom needs no source of credit in
a finite template.
-/
@[expose] public section
noncomputable section
namespace OrderLaws.Diagram
open scoped Classical

variable {D E F : Diagram} {S A B C : Set ℕ} {n i : ℕ} {a : Atom} {μ ν : Law World}

def Partial (D : Diagram) (S : Set ℕ) (n : ℕ) (μ : Law World) :=
  ∀ a : Atom, a.valid → a.rank ≤ n → a.span ⊆ S → μ.ev (D.cost a) ≤ D.limitAt a (n+1)

theorem Legal.partial (h : D.Legal S μ) (n : ℕ) : D.Partial S n μ :=
  fun a ha _ hs => h.1 a ha hs (n+1)

theorem Partial.copy (hd : D.Partial S n μ) (h : ∀ i ≤ n, D.Match E S i) :
    E.Partial S n μ := by
  intro a hv hr hs
  rw [← cost_eq ((h _ hr).2 a hv rfl hs),limitAt,
    ← before_eq (n := n+1) (S := S) (fun i hi => (h i (Nat.le_of_lt_succ hi)).1) hs]
  exact hd a hv hr hs

theorem Partial.mix (hd : D.Partial S n μ) (he : D.Partial S n ν)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : D.Partial S n (μ.mix ν t ht ht') := by
  intro a hv hr hs
  rw [Law.mix_ev]
  linarith [mul_le_mul_of_nonneg_left (hd _ hv hr hs) (sub_nonneg.mpr ht'),
    mul_le_mul_of_nonneg_left (he _ hv hr hs) ht]

theorem Partial.limit (hd : D.Partial S n μ) (hv : a.valid) (hr : a.rank ≤ i)
    (hi : i ≤ n) (hs : a.span ⊆ S) :
    μ.ev (D.cost a) ≤ D.limitAt a (i+1) :=
  (hd _ hv (hr.trans hi) hs).trans (D.limit_anti a (Nat.succ_le_succ hi))

theorem partial_funded (hb : D.Partial B n μ) (hc : D.Partial C n μ)
    (hi : i ≤ n)
    (old : ∀ a ∈ pool (B ∪ C) i, Mixed a B C → ¬D.Large μ i a)
    (fresh : ∀ a : Atom, a.valid → a.rank = i → a.span ⊆ B ∪ C → Mixed a B C →
      μ.ev (D.cost a) ≤ 2 * funds (i+1)) : D.Funded (B ∪ C) μ i := by
  constructor
  · intro a ha hl
    have h : μ.ev (D.cost a) ≤ D.limitAt a (i+1) := by
      by_cases h₁ : a.span ⊆ B
      · exact hb.limit ha.1 ha.2.1.le hi h₁
      by_cases h₂ : a.span ⊆ C
      · exact hc.limit ha.1 ha.2.1.le hi h₂
      exact (old _ ha ⟨h₁,h₂⟩ hl).elim
    rw [limitAt,before_next] at h
    rw [ev_delta]
    linarith
  · intro a hv hr hs
    have short (h : μ.ev (D.cost a) ≤ D.limitAt a (i+1)) :
        μ.ev (D.cost a) ≤ 2 * funds (i+1) := by
      rwa [limitAt,D.before_zero (by omega),zero_add] at h
    by_cases h₁ : a.span ⊆ B
    · exact short (hb.limit hv hr.le hi h₁)
    by_cases h₂ : a.span ⊆ C
    · exact short (hc.limit hv hr.le hi h₂)
    exact fresh _ hv hr hs ⟨h₁,h₂⟩

def patch (D : Diagram) (B C : Set ℕ) (n : ℕ) (μ : Law World) (q : Atom → Prop) : Diagram :=
  ⟨D.f,fun a => if Mixed a B C then (if a.rank < n then q a else ordinary μ a) else D.yes a⟩

theorem patch_eq (D : Diagram) (B C : Set ℕ) (n : ℕ) (μ : Law World) (q : Atom → Prop)
    {a : Atom} (hr : a.rank < n) :
    (D.patch B C n μ q).yes a = if Mixed a B C then q a else D.yes a := by
  simp only [patch,ite_eq_left hr]

theorem patch_alike (D : Diagram) (n : ℕ) (μ : Law World) (q : Atom → Prop)
    (sub : A ⊆ B ∨ A ⊆ C) (i : ℕ) : D.Alike (D.patch B C n μ q) A i := by
  have sig : D.Signs (D.patch B C n μ q) A i := by
    intro a _ _ hs
    have hn : ¬Mixed a B C := fun hm =>
      sub.elim (fun h => hm.1 (hs.trans h)) (fun h => hm.2 (hs.trans h))
    simp only [patch,ite_eq_right hn]
  exact ⟨⟨sig,fun _ _ _ _ => rfl⟩,⟨fun a ha hr hs => (sig a ha hr hs).symm,fun _ _ _ _ => rfl⟩⟩

/-- There are no numerical hypotheses on the distribution of relations
internal to the two sides beyond the indicated finite constraints. -/
theorem patch_rules (base : ∀ i ≤ n, D.Rule (B ∪ C) i)
    (hb : D.Partial B n μ) (hc : D.Partial C n μ)
    (free : ∀ i ≤ n, D.FreeAt i B (B ∪ C))
    {q : Atom → Prop}
    (cost : ∀ a ∈ pool (B ∪ C) n, Mixed a B C →
      μ.ev (signCost (q a) a) ≤ funds n / 2) :
    ∀ i ≤ n, (D.patch B C n μ q).Rule (B ∪ C) i := by
  let E := D.patch B C n μ q
  have left (i) : D.Match E B i :=
    (D.patch_alike n μ q (Or.inl Set.Subset.rfl) i).weak
  have right (i) : D.Match E C i :=
    (D.patch_alike n μ q (Or.inr Set.Subset.rfl) i).weak
  have small (a : Atom) (ha : a ∈ pool (B ∪ C) n) (hm : Mixed a B C) :
      μ.ev (E.cost a) ≤ funds n / 2 := by
    have e : E.cost a = signCost (q a) a := by
      ext
      simp only [E,Diagram.cost,patch_eq _ _ _ _ _ _ ha.2.1,ite_eq_left hm,signCost]
    rw [e]
    exact cost _ ha hm
  intro i hi
  have old (a : Atom) (ha : a ∈ pool (B ∪ C) i) (hm : Mixed a B C) : ¬E.Large μ i a := by
    rw [Large,ev_delta]
    have hs := small a ⟨ha.1,ha.2.1.trans_le hi,ha.2.2⟩ hm
    linarith [funds_anti hi,E.before_nonneg a i]
  have funded : E.Funded (B ∪ C) μ i := by
    apply partial_funded (hb.copy fun i _ => left i) (hc.copy fun i _ => right i) hi old
    intro a hv hr hs hm
    rcases hi.eq_or_lt with rfl|lt
    · have e : E.cost a = signCost (ordinary μ a) a := by
        ext
        simp only [E,Diagram.cost,patch,ite_eq_left hm,ite_eq_right (not_lt_of_ge hr.ge),signCost]
      rw [e]
      exact (sign_ordinary μ a).trans (by linarith [funds_pos (i+1)])
    · have b := small a ⟨hv,hr.trans_lt lt,hs⟩ hm
      linarith [funds_anti (show i+1 ≤ n from lt),funds_pos n]
  apply E.combine_step funded ((base i hi).restrict Set.subset_union_left |>.copy
      (fun j _ => left j)) ((base i hi).restrict Set.subset_union_right |>.copy
      (fun j _ => right j)) (free i hi)
  intro a ha hl
  by_contra hm
  exact old a ha (not_or.mp hm) hl

end OrderLaws.Diagram
end
end
