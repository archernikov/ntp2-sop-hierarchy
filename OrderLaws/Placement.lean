module
public import OrderLaws.Statistics
public import OrderLaws.Separation

/-!
# Counting the positions of a tuple in a linear order

Each term is coded by the numbers of parameter positions strictly
before and after it. The corresponding two cuts are nested, so the
counts determine the cuts even with repeated parameters. Also record
the comparisons within the tuple itself.
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open scoped Classical
variable {I J K : Type} {r : ℕ}

namespace Placement

def lower (o : World) (y : K → ℕ) (x : ℕ) := {j | o.lt (y j) x}

def upper (o : World) (y : K → ℕ) (x : ℕ) := {j | o.lt x (y j)}

theorem nested {A B : Set K} [Finite K] (h : A ⊆ B ∨ B ⊆ A) (e : A.ncard = B.ncard) :
    A = B :=
  h.elim (fun s => Set.eq_of_subset_of_ncard_le s e.ge (Set.toFinite _))
    (fun s => (Set.eq_of_subset_of_ncard_le s e.le (Set.toFinite _)).symm)

theorem lower_eq [Finite K] {o : World} {y : K → ℕ} {a b}
    (he : (lower o y a).ncard = (lower o y b).ncard) : lower o y a = lower o y b := by
  by_cases h : a = b
  · rw [h]
  apply nested _ he
  rcases o.tot h with l|l
  · exact Or.inl fun _ hx => o.tr hx l
  · exact Or.inr fun _ hx => o.tr hx l

theorem upper_eq [Finite K] {o : World} {y : K → ℕ} {a b}
    (he : (upper o y a).ncard = (upper o y b).ncard) : upper o y a = upper o y b := by
  by_cases h : a = b
  · rw [h]
  apply nested _ he
  rcases o.tot h with l|l
  · exact Or.inr fun _ hx => o.tr l hx
  · exact Or.inl fun _ hx => o.tr l hx

def count [Finite K] (A : Set K) : Fin (Nat.card K + 1) :=
  ⟨A.ncard,Nat.lt_succ_of_le (by rw [← Set.ncard_univ]
                                 exact Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ)⟩

abbrev Code (I K : Type) :=
  (I → I → Prop) × (I → Fin (Nat.card K+1)) × (I → Fin (Nat.card K+1))

def code [Finite K] (o : World) (y : K → ℕ) (x : I → ℕ) : Code I K :=
  ⟨fun i j => o.lt (x i) (x j),fun i => count (lower o y (x i)),
    fun i => count (upper o y (x i))⟩

theorem compare [Finite K] {o : World} {y : K → ℕ} {x z : I → ℕ}
    (h : code o y x = code o y z) (i j : I ⊕ K) :
    o.lt (Sum.elim x y i) (Sum.elim x y j) ↔ o.lt (Sum.elim z y i) (Sum.elim z y j) := by
  rcases i with a|a <;> rcases j with b|b
  · exact Iff.of_eq (congrArg (fun c : Code I K => c.1 a b) h)
  · have e : upper o y (x a) = upper o y (z a) :=
      upper_eq (congrArg (fun c : Code I K => (c.2.2 a).val) h)
    exact Set.ext_iff.mp e b
  · have e : lower o y (x b) = lower o y (z b) :=
      lower_eq (congrArg (fun c : Code I K => (c.2.1 b).val) h)
    exact Set.ext_iff.mp e a
  · rfl

theorem test [Finite J] {o : World} {y : Fin r → J → ℕ} {x z : I → ℕ} {n}
    (h : code o (Function.uncurry y) x = code o (Function.uncurry y) z)
    (i : Fin r) (t : TestOn (I ⊕ J) n) :
    (t.atTuple (Sum.elim x (y i))).pay o = (t.atTuple (Sum.elim z (y i))).pay o := by
  let into : I ⊕ J → I ⊕ (Fin r × J) := Sum.map id (Prod.mk i)
  have e (u : I → ℕ) : Sum.elim u (y i) = Sum.elim u (Function.uncurry y) ∘ into := by
    ext a
    cases a <;> rfl
  rw [e x,e z]
  apply congrArg t.1.val.h
  exact funext fun a => funext fun b => propext (compare h (into (t.2 a)) (into (t.2 b)))

def coefficient (I J : Type) :=
  Nat.card (I → I → Prop) * (Nat.card J + 1) ^ (Nat.card I + Nat.card I)

def degree (I : Type) := Nat.card I + Nat.card I

theorem card_code [Finite I] [Finite J] (hr : 0 < r) :
    Nat.card (Code I (Fin r × J)) ≤ coefficient I J * r ^ degree I := by
  unfold Code coefficient degree
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun (α := I) (β := Fin _),
    Nat.card_fin,Nat.card_prod,Nat.card_fin,← pow_add,mul_assoc,← mul_pow]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  rw [add_mul,one_mul,Nat.mul_comm (Nat.card J) r]
  exact Nat.add_le_add_left hr _

theorem range_le {X Y Z : Type} [Finite Y] {f : X → Y} {g : X → Z}
    (h : ∀ a b, f a = f b → g a = g b) : (Set.range g).ncard ≤ Nat.card Y := by
  let e (z : ↥(Set.range g)) := f z.property.choose
  have inj : Function.Injective e := by
    intro a b eq
    have he := h _ _ (show f a.property.choose = f b.property.choose from eq)
    rw [a.property.choose_spec,b.property.choose_spec] at he
    exact Subtype.ext he
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_injective e inj

theorem range_bound [Finite I] [Finite J] {n : ℕ} {A : Type}
    (hr : 0 < r) (o : World) (x : A → I → ℕ) (y : Fin r → J → ℕ)
    (t : Fin r → TestOn (I ⊕ J) n) (f : Fin r → ℝ → ℝ) :
    (Set.range (fun a i => f i ((t i).atTuple (Sum.elim (x a) (y i)) |>.pay o))).ncard ≤
      coefficient I J * r^degree I := by
  apply le_trans _ (card_code hr)
  apply range_le (f := fun a => code o (Function.uncurry y) (x a))
  intro a b h
  exact funext fun i => congrArg (f i) (test h i (t i))

end Placement
end OrderLaws
end
end
