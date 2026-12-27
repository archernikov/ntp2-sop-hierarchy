module
public import OrderLaws.Reverse
public import OrderLaws.Ramsey

/-! # Selecting two columns disjoint from forbidden moving coordinates -/
@[expose] public section
noncomputable section
namespace OrderLaws
open scoped Classical
variable {I J K L : Type} {U : I → K → ℕ} {W : Set ℕ} {m n : ℕ}

def Safe (U : I → K → ℕ) (W : Set ℕ) (i : I) :=
  ∀ x ∈ Set.range (U i), x ∈ W → x ∈ root U

theorem safe_pair [LinearOrder I] [Finite L] (h : Separate U)
    (hf : W.Finite) (f : Fin m → I) (inj : Function.Injective f)
    (color : I → L) (size : Nat.card L + W.ncard < m) :
    ∃ i j, i ∈ Set.range f ∧ j ∈ Set.range f ∧ i < j ∧
      color i = color j ∧ Safe U W i ∧ Safe U W j := by
  let bad (i : Fin m) := ∃ x, x ∈ Set.range (U (f i)) ∧ x ∈ W ∧ x ∉ root U
  let label (i : Fin m) : L ⊕ ↥W :=
    if hi : bad i then .inr ⟨hi.choose,hi.choose_spec.2.1⟩ else .inl (color (f i))
  have := hf.to_subtype
  have hn : ¬Function.Injective label := by
    intro he
    have b := Nat.card_le_card_of_injective label he
    rw [Nat.card_fin,Nat.card_sum,Nat.card_coe_set_eq] at b
    exact Nat.not_lt.mpr b size
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a,b,eq,ne⟩ := hn
  have ne' := inj.ne ne
  have safe (i) (hi : ¬bad i) : Safe U W (f i) :=
    fun x hx hw => by_contra fun hr => hi ⟨x,hx,hw,hr⟩
  unfold label at eq
  split at eq <;> split at eq <;> try contradiction
  · rename_i ha hb
    have e : ha.choose = hb.choose := congrArg Subtype.val (Sum.inr.inj eq)
    exact (ha.choose_spec.2.2 (h _ _ ne' _ ha.choose_spec.1 (e.symm ▸ hb.choose_spec.1))).elim
  · rename_i ha hb
    have e := Sum.inl.inj eq
    rcases lt_or_gt_of_ne ne' with lt|lt
    · exact ⟨_,_,⟨a,rfl⟩,⟨b,rfl⟩,lt,e,safe a ha,safe b hb⟩
    · exact ⟨_,_,⟨b,rfl⟩,⟨a,rfl⟩,lt,e.symm,safe b hb,safe a ha⟩

abbrev Four := Bool × Bool

def quad (a b c d : I) (z : Four) :=
  if z.1 then pair c d z.2 else pair a b z.2

theorem quad_inj [LinearOrder I] {a b c d : I} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Function.Injective (quad a b c d) := by
  have earlier (i j) : pair a b i < pair c d j := by
    have ha : pair a b i ≤ b := by cases i; exact hab.le; exact le_rfl
    have hc : c ≤ pair c d j := by cases j; exact le_rfl; exact hcd.le
    exact (ha.trans_lt hbc).trans_le hc
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  cases i <;> cases k
  · exact congrArg (Prod.mk false) (pair_injective hab.ne e)
  · exact ((earlier j l).ne e).elim
  · exact ((earlier l j).ne e.symm).elim
  · exact congrArg (Prod.mk true) (pair_injective hcd.ne e)

theorem quad_avoids {a b c d : I} (ha : Safe U W a) (hb : Safe U W b)
    (hc : Safe U W c) (hd : Safe U W d) : Avoids (U ∘ quad a b c d) W := by
  rintro x ⟨⟨i,j⟩,hx⟩ hw
  have hr : x ∈ root U := by
    cases i <;> cases j
    · exact ha x hx hw
    · exact hb x hx hw
    · exact hc x hx hw
    · exact hd x hx hw
  obtain ⟨u,hu⟩ := hr
  exact ⟨u,fun _ => hu _⟩

end OrderLaws
end
end
