module

public import OrderLaws.Layer

/-! # The asymmetric amalgamation argument -/

@[expose] public section
noncomputable section
namespace OrderLaws.Layer
variable {V I W : Type} (D : Layer V I W)

private theorem smaller {K L : Finset I} {A : Set V} (h : K ⊂ L)
    (ho : D.ok L) (hp : D.Permit D.names K A)
    (pr : D.pass K A) (ne : K.Nonempty) :
    D.Feasible K A (D.s.δ - gap D.s.δ (L.card - 1)) := by
  have hle := (Finset.ssubset_def.mp h).1
  have hsmall := Finset.card_lt_card h
  have f := D.sound (D.hered hle ho) ne hp pr
  exact D.toFrame.feasible_mono f (sub_le_sub_left (gap_anti D.s.pos D.s.small
    (show K.card ≤ L.card - 1 by omega)) D.s.δ)

/-- A covering point of an active large atom must be omitted. -/
theorem outside {L : Finset I} {A : Set V} (hp : D.Permit D.names L A)
    {i : I} (hi : i ∈ L) (hl : D.Large i) :
    ∃ x ∈ D.supp i, x ∉ A ∧ ∀ y ∈ D.supp i, x ≠ y → D.names x y := by
  obtain ⟨x,hx,hn⟩ := D.owner i hl
  obtain ⟨y,hy,hya⟩ := hp.1 i hi
  refine ⟨x,hx,?_,hn⟩
  intro ha
  have ne : x ≠ y := by rintro rfl; contradiction
  exact hya (hp.2 x ⟨i,hi,hx⟩ ha y ⟨i,hi,hy⟩ (hn y hy ne))

/-- The second side may name vertices of the first side. -/
theorem amalgam {B C : Set V} (hB : D.On B) (hC : D.On C)
    (closed : ∀ x ∈ B, ∀ y, D.names x y → y ∈ B)
    (noMixed : ∀ i, D.Large i → D.supp i ⊆ B ∨ D.supp i ⊆ C) :
    D.Legal := by
  classical
  apply D.of_large
  intro L A ho hn hp hl
  by_cases allB : D.vertices L ⊆ B
  · exact hB L A ho hn hp allB
  by_cases allC : D.vertices L ⊆ C
  · exact hC L A ho hn hp allC
  let K := L.filter fun i => ¬ (D.supp i ⊆ B)
  let J := L.filter fun i => D.supp i ⊆ B
  have subK : K ⊆ L := Finset.filter_subset ..
  have subJ : J ⊆ L := Finset.filter_subset ..
  have inC : D.vertices K ⊆ C := by
    rintro x ⟨i,hi,hx⟩
    have ⟨h,hnb⟩ := Finset.mem_filter.mp hi
    exact ((noMixed i (hl i h)).resolve_left hnb) hx
  have inB : D.vertices J ⊆ B := by
    rintro x ⟨i,hi,hx⟩
    exact (Finset.mem_filter.mp hi).2 hx
  have klt : K ⊂ L := Finset.ssubset_def.mpr ⟨subK, fun h =>
    allC ((D.toFrame.vertices_mono h).trans inC)⟩
  have jlt : J ⊂ L := Finset.ssubset_def.mpr ⟨subJ, fun h =>
    allB ((D.toFrame.vertices_mono h).trans inB)⟩
  have kn : K.Nonempty := by
    by_contra he
    apply allB
    rintro x ⟨i,hi,hx⟩
    by_cases hb : D.supp i ⊆ B
    · exact hb hx
    · exact (he ⟨i, Finset.mem_filter.mpr ⟨hi,hb⟩⟩).elim
  have jn : J.Nonempty := by
    by_contra he
    apply allC
    rintro x ⟨i,hi,hx⟩
    apply inC
    exact ⟨i,Finset.mem_filter.mpr ⟨hi, fun hb => he ⟨i,Finset.mem_filter.mpr ⟨hi,hb⟩⟩⟩,hx⟩
  have kp : D.Permit D.names K (A ∪ B) := by
    constructor
    · intro i hi
      have ⟨h,hb⟩ := Finset.mem_filter.mp hi
      obtain ⟨x,hx,ha,hx'⟩ := D.outside hp h (hl i h)
      refine ⟨x,hx,?_⟩
      rintro (contra|xb)
      · exact ha contra
      · apply hb
        intro y hy
        by_cases eq : x = y
        · exact eq ▸ xb
        · exact closed x xb y (hx' y hy eq)
    · rintro x hx (ha|hb) y hy hxy
      · exact Or.inl ((D.toFrame.permit_mono subK hp).2 x hx ha y hy hxy)
      · exact Or.inr (closed x hb y hxy)
  have jp := D.toFrame.permit_mono subJ hp
  obtain ⟨ν,hν,first⟩ := D.smaller klt ho kp (hC K _ (D.hered subK ho) kn kp inC) kn
  obtain ⟨η,hη,second⟩ := D.smaller jlt ho jp (hB J _ (D.hered subJ ho) jn jp inB) jn
  let m := L.card - 1
  have pos := Finset.card_pos.mpr hn
  have hcard : m + 1 = L.card := by unfold m; omega
  obtain ⟨ζ,hζ,mix⟩ := D.mix (D.mono Set.subset_union_left hν) hη
    (D.s.weight_01 m).1 (D.s.weight_01 m).2
  apply D.forced ho hn hp
  refine ⟨ζ,hζ,?_⟩
  intro i hi
  rw [mix, ← hcard]
  by_cases hb : D.supp i ⊆ B
  · have eq := D.localVal hν (hb.trans Set.subset_union_right)
    have bd := D.bound i
    rw [← eq] at bd
    exact D.s.improve (hcard.trans_le (D.cap ho)) bd
      (second i (Finset.mem_filter.mpr ⟨hi,hb⟩))
  · exact D.s.stay (D.osc _ _ _) (first i (Finset.mem_filter.mpr ⟨hi,hb⟩))

end OrderLaws.Layer
end
end
