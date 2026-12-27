module
public import OrderLaws.Marginals
public import OrderLaws.Mixture

/-!
# Amalgamation of the inequalities at one level

For a set T meeting both sides outside their intersection, improve on
C ∩ T fixing A ∪ B, then on B ∩ T fixing A. Mixing the two resulting
laws with the original law gives the required strict margin on T.
-/
@[expose] public section
noncomputable section
namespace OrderLaws.Diagram
open scoped Classical

variable {S A B C T : Set ℕ} {n : ℕ} {μ : Law World}
variable {D : Diagram}

theorem Funded.upper (h : D.Funded S μ n) {a : Atom} (ha : a ∈ pool S n) :
    μ.ev (D.delta a n) ≤ funds n := by
  by_cases hl : D.Large μ n a
  · linarith [h.old a ha hl,D.credit_le a n]
  · unfold Large at hl
    linarith [funds_pos n]

theorem Funded.cover (h : D.Funded S μ n) {a : Atom} (ha : a ∈ pool S n)
    (hl : D.Large μ n a) : D.covers n a := by
  by_contra hc
  have e := h.old a ha hl
  simp only [credit,hc,and_false,ite_false] at e
  unfold Large at hl
  have hn := (Nat.zero_le _).trans_lt ha.2.1
  linarith [funds_next hn, funds_pos n]

theorem FreeAt.support (hb : D.FreeAt n B T) {a : Atom} (hs : a.span ⊆ T)
    {x : ℕ} (hx : x ∈ B) (h : ∀ y ∈ a.span, x ≠ y → D.names n x y) :
    a.span ⊆ B := by
  intro y hy
  by_cases hxy : x = y
  · exact hxy ▸ hx
  · exact hb x hx y (hs hy) (h y hy hxy)

theorem smaller (hf : T.Finite) (hb : ¬ T ⊆ B) :
    (B ∩ T).ncard ≤ T.ncard - 1 := by
  have h : B ∩ T ⊂ T := ⟨Set.inter_subset_right,fun e => hb (e.trans Set.inter_subset_left)⟩
  have := Set.ncard_lt_ncard h hf
  omega

theorem combine_step (D : Diagram) (hp : D.Funded (B ∪ C) μ n)
    (hB : D.Rule B n) (hC : D.Rule C n) (fb : D.FreeAt n B (B ∪ C))
    (sides : ∀ a ∈ pool (B ∪ C) n, D.Large μ n a → a.span ⊆ B ∨ a.span ⊆ C) :
    D.Rule (B ∪ C) n := by
  intro T A hf ht hn ha fa
  by_cases sb : T ⊆ B
  · exact hB T A hf sb hn ha fa
  by_cases sc : T ⊆ C
  · exact hC T A hf sc hn ha fa
  have freeB : D.FreeAt n (A ∩ (B ∩ T)) (B ∩ T) :=
    fun x hx y hy h => ⟨fa x hx.1 y hy.2 h,hy⟩
  have freeC : D.FreeAt n ((A ∪ B) ∩ (C ∩ T)) (C ∩ T) := by
    intro x hx y hy h
    refine ⟨?_,hy⟩
    rcases hx.1 with hx'|hx'
    · exact Or.inl (fa x hx' y hy.2 h)
    · exact Or.inr (fb x hx' y (ht hy.2) h)
  have b := smaller hf sb
  have c := smaller hf sc
  have hn' : T.ncard - 1 ≤ n := by omega
  obtain ⟨νB,eqB,bdB⟩ := (hB.restrict Set.inter_subset_left).improve
    (hf.subset Set.inter_subset_right) (b.trans hn') freeB
    (hp.fresh.restrict fun _ hx => ht hx.2.2)
  obtain ⟨νC,eqC,bdC⟩ := (hC.restrict Set.inter_subset_left).improve
    (hf.subset Set.inter_subset_right) (c.trans hn') freeC
    (hp.fresh.restrict fun _ hx => ht hx.2.2)
  let p := gap (funds n) (T.ncard - 1)
  have pos : 0 < p := gap_pos (funds_pos n) _
  have small : p ≤ funds n := gap_small _ _
  have sm : funds n ≤ 1/100 := funds_small n
  have tg : gap (funds n) T.ncard = p^4 := by
    have ne := Set.ncard_lt_ncard ha hf
    unfold p
    rw [← gap_succ, Nat.sub_add_cancel (by omega)]
  let ρ := μ.mix νC (p/4) (by positivity) (by linarith)
  let ν := ρ.mix νB (p^2/16) (by positivity) (by nlinarith)
  have hρ : Obs.SameLaw (A ∪ B) μ ρ :=
    Obs.same_mix (fun _ _ => rfl) eqC _ _
  have hν : Obs.SameLaw A μ ν :=
    Obs.same_mix (Obs.same_mono Set.subset_union_left hρ) eqB _ _
  refine ⟨ν,?_,?_⟩
  · intro a hv he hs
    rw [Obs.same_mono hs hν _ (D.loc_cost a)]
    exact hp.fresh a hv he ((hs.trans ha.1).trans ht)
  intro a hv notA
  have h : a ∈ pool (B ∪ C) n := ⟨hv.1,hv.2.1,hv.2.2.trans ht⟩
  rw [tg]
  apply two_mixtures pos small sm (D.delta_osc a n νC μ) (D.delta_osc a n νB ρ) (hp.upper h)
  by_cases large : D.Large μ n a
  · by_cases hb : a.span ⊆ B
    · left
      refine ⟨Obs.same_mono (hb.trans Set.subset_union_right) eqC _ (D.loc_delta a n),?_⟩
      have l := bdB a ⟨hv.1,hv.2.1,Set.subset_inter hb hv.2.2⟩ notA
      unfold p
      linarith [gap_decreases n b]
    right; left
    have hc := (sides a h large).resolve_left hb
    have mixed : ¬ a.span ⊆ A ∪ B := by
      intro hab
      obtain ⟨x,hx,he⟩ := hp.cover h large
      rcases hab hx with hx'|hx'
      · exact notA (fa.support hv.2.2 hx' he)
      · exact hb (fb.support h.2.2 hx' he)
    have l := bdC a ⟨hv.1,hv.2.1,Set.subset_inter hc hv.2.2⟩ mixed
    unfold p
    linarith [gap_decreases n c]
  · exact Or.inr (Or.inr (le_of_not_gt large))

theorem combine (D : Diagram) (hp : D.Paid (B ∪ C) μ)
    (hB : D.Rule B n) (hC : D.Rule C n) (fb : D.FreeAt n B (B ∪ C))
    (sides : ∀ a ∈ pool (B ∪ C) n, D.Large μ n a → a.span ⊆ B ∨ a.span ⊆ C) :
    D.Rule (B ∪ C) n :=
  D.combine_step (D.funded hp n) hB hC fb sides

end OrderLaws.Diagram
end
end
