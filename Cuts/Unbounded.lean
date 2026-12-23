module
public import Cuts.Projections
public import Cuts.Powers
public import Cuts.PairColors

/-!
From unbounded chains to arbitrarily long finite chains in one
variable. Color each ordered pair by a failed formula at a strict
difference and a function assigning finite antecedents to formulas
at the later position. The color set does not depend on the model
or on the length of the chain.
-/
open FirstOrder FirstOrder.Language
namespace SimplicityViaCuts
@[expose] public section
variable {L : Language.{0,0}} {T : L.Theory} {M α β δ I : Type} [L.Structure M]

def Part (φ : δ → L.Formula (α ⊕ β)) (u : Finset δ) (x : α → M) (y : β → M) :=
  ∀ d ∈ u, Holds (φ d) x y

theorem part_def (φ : δ → L.Formula (α ⊕ β)) (u : Finset δ) :
    Fam L (Part (M := M) φ u) := by
  apply Fam.mk
  let P := fun (v : α ⊕ β → M) (i : u) => Holds (φ i.val) (v ∘ Sum.inl) (v ∘ Sum.inr)
  refine (Def.all (S := P) (fun i => (Fam.holds (φ i.val)).app Sum.inl Sum.inr)).congr ?_
  exact fun _ => ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h _ i.property⟩

abbrev Paint (δ : Type) := δ × (δ → Finset δ)

def Painted (φ : δ → L.Formula (α ⊕ β)) (a b : β → M) (p : Paint δ) :=
  (∃ x, Section φ x b ∧ ¬ Holds (φ p.1) x a) ∧
  ∀ d x, Part φ (p.2 d) x a → Holds (φ d) x b

theorem Increasing.paint [Nonempty M] [LinearOrder I] {φ : δ → L.Formula (α ⊕ β)}
    {c : I → β → M} (h : Increasing φ c) {i j : I} (e : i < j) :
    ∃ p, Painted φ (c i) (c j) p := by
  obtain ⟨he,x,hx,hy⟩ := h i j e
  obtain ⟨d,hd⟩ := not_forall.mp hy
  choose u hu using Power.finite_implication he
  exact ⟨(d,u),⟨x,hx,hd⟩,hu⟩

theorem Unbounded.homogeneous {φ : δ → L.Formula (α ⊕ β)} (h : Unbounded T φ) :
    ∃ (M : T.ModelType.{0,0,0}) (c : ℕ → β → M) (p : Paint δ),
      ∀ i j, i < j → Painted φ (c i) (c j) p := by
  classical
  obtain ⟨J,o,hJ⟩ := PairColors.partition (Option (Paint δ))
  obtain ⟨N,c,hc⟩ := h J
  let k (i j : J) := if e : i < j then some (Classical.choose (hc.paint e)) else none
  obtain ⟨f,p,hf,hp⟩ := hJ k
  have someP (i j) (hij : i < j) :
      some (Classical.choose (hc.paint (hf hij))) = p := by
    simpa only [k,dite_eq_left (hf hij)] using hp i j hij
  let d := Classical.choose (hc.paint (hf (Nat.zero_lt_succ 0)))
  have hd : some d = p := someP _ _ (Nat.zero_lt_succ 0)
  refine ⟨N,c ∘ f,d,fun i j hij => ?_⟩
  rw [← Option.some.inj ((someP i j hij).trans hd.symm)]
  exact Classical.choose_spec (hc.paint (hf hij))

theorem Painted.finite [Nonempty M] {φ : δ → L.Formula (α ⊕ β)} {c : ℕ → β → M}
    {p : Paint δ} (h : ∀ i j, i < j → Painted φ (c i) (c j) p) :
    ∃ s : Finset α, Stairs L M s := by
  classical
  obtain ⟨s,_,hs⟩ := (Fam.holds (M := M) (φ p.1)).depends
  let f := fun u : Finset δ => u ∪ u.biUnion p.2
  let u : ℕ → Finset δ := Nat.rec {p.1} (fun _ v => f v)
  let Q := fun n => Projection s (Part (M := M) φ (u n))
  refine ⟨s,β → M,Q,fun n => (part_def φ (u n)).projection _,?_,?_⟩
  · rintro i x y ⟨z,hz,he⟩
    exact ⟨z,hz,fun d hd => he d (Finset.mem_union_left _ hd)⟩
  intro n m
  refine ⟨fun i => c i.val,fun i j hij => ?_⟩
  obtain ⟨⟨x,hx,hn⟩,he⟩ := h i.val j.val hij
  constructor
  · rintro k y ⟨z,hz,hd⟩
    refine ⟨z,hz,fun d h' => he _ _ ?_⟩
    intro e he'
    exact hd _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨d,h',he'⟩))
  · refine ⟨x ∘ Subtype.val,⟨x,rfl,fun d _ => hx d⟩,?_⟩
    rintro ⟨z,hz,hg⟩
    apply hn
    apply (hs z x _ _ (fun d hd => congrFun hz (⟨d,hd⟩ : s)) (fun _ _ => rfl)).mp
    exact hg _ (Finset.mem_singleton_self _)

theorem TypeOrder.single (h : TypeOrder T) :
    ∃ M : T.ModelType.{0,0,0}, Stairs L M Unit := by
  obtain ⟨_,_,_,_,he⟩ := h
  obtain ⟨N,_,_,hp⟩ := he.homogeneous
  obtain ⟨_,hs⟩ := Painted.finite hp
  exact ⟨N,hs.single⟩

end
end SimplicityViaCuts
