module
public import Cuts.Profiles

/-!
The one-variable height theorem on the rational order. In a
countably saturated elementary extension, the full-language
indiscernibles support all parameter moves used in the proof.
-/

open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section
variable {L : Language.{0,0}} {T : L.Theory} {M α β I : Type}
  [L.Structure M] [LinearOrder I]

def AllHeights (φ : ℕ → L.Formula (α ⊕ β)) (c : I → β → M) :=
  ∀ g : I → ℕ → Prop, (∃ x, ∀ t i, Holds (φ i) x (c t) ↔ g t i) ↔ Allowed g

theorem AllHeights.necessary {φ : ℕ → L.Formula (α ⊕ β)} {c : I → β → M}
    (h : AllHeights φ c) (x : α → M) : Allowed (fun t i => Holds (φ i) x (c t)) :=
  (h _).mp ⟨x,fun _ _ => Iff.rfl⟩

theorem AllHeights.scaled {φ : ℕ → L.Formula (α ⊕ β)} {c : I → β → M}
    (h : AllHeights φ c) : Scaled φ c := by
  intro s t hst
  let g := fun q (_ : ℕ) => s < q
  have hg : Allowed g := ⟨fun _ _ => id,fun _ _ e _ h' => lt_trans h' e⟩
  obtain ⟨x,hx⟩ := (h g).mpr hg
  exact ⟨fun i y => (AllHeights.necessary h y).2 s t hst i,
    x,fun i => (hx t i).mpr hst,fun h' => (lt_irrefl _) ((hx _ _).mp h')⟩

theorem rational_heights [Finite α] [Nonempty M] [M ⊨ T] {φ : ℕ → L.Formula (α ⊕ β)}
    {c : ℚ → β → M} (ns : ¬ SOP T) (hd : GlobalDown φ) (hi : IndSequence L c)
    (hs : Scaled φ c) (sat : CountSat L M) :
    AllHeights (fun i => φ (i+1)) c := by
  let H : Scale (α → M) (β → M) :=
    ⟨c,fun i => Holds (φ i),hd M,fun i s t h => (hs s t h).1 i,fun s t h => (hs s t h).2⟩
  have hm : H.Moves := Scale.moves_of_ind hs hd hi sat
  have hu : ∀ i, Uniform L (H.p i) := fun i => (Fam.holds (φ i)).uniform
  exact Scale.profiles (H.reversible hu hm sat ns) hm hu sat

theorem TypeOrder.rational (h : TypeOrder T) (ns : ¬ SOP T) :
    ∃ (β : Type) (_ : Countable β) (φ : ℕ → L.Formula (Unit ⊕ β)),
      GlobalDown φ ∧ ∃ (M : T.ModelType.{0,0,0}) (c : ℚ → β → M),
        IndSequence L c ∧ AllHeights φ c := by
  obtain ⟨M,hm⟩ := h.single
  obtain ⟨β,hβ,φ,hd,hs⟩ := hm.stretch (T := T)
  obtain ⟨N,c,hi,hc⟩ := hs ℚ
  have : OmegaPower N ⊨ T := power_model _
  let e : N ↪ₑ[L] OmegaPower N := diagonalEmbedding L
  have he := IndSequence.map hi e
  exact ⟨β,hβ,fun i => φ (i+1),fun K _ i => hd K (i+1),
    .of T (OmegaPower N),fun q => e ∘ c q,he,
    rational_heights ns hd he (Scaled.map hc e) power_sat⟩

end
end SimplicityViaCuts
