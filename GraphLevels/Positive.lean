module
public import Cuts.Crossing
public import Mathlib.Data.Set.Card

/-!
# Positive maximality for graphs

We prove the finite graph characterization of PM⁽²⁾. Complete multipartite
graphs give TP₂. Intersection graphs of initial and final segments of
finite chains give SOP₃.
-/

@[expose] public section
namespace SimplicityViaCuts
open FirstOrder FirstOrder.Language
variable {X Y : Type} {L : Language.{0,0}} {T : L.Theory}

/-- All cliques have a common realization and each nonedge between
distinct vertices gives inconsistent instances. -/
def AllFiniteGraphs (R : X → Y → Prop) : Prop :=
  ∀ (V : Type) [Finite V] (E : V → V → Prop),
    (∀ a b, E a b → E b a) → (∀ a, ¬E a a) →
    ∃ d : V → Y,
      (∀ a b, a ≠ b → ¬E a b → ¬ ∃ x, R x (d a) ∧ R x (d b)) ∧
      ∀ S : Set V, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → E a b) → ∃ x, ∀ a ∈ S, R x (d a)

/-- Positive patterns in which every required inconsistent set is a
pair. The condition on C and I is reasonableness in the positive case. -/
def AllPositivePairPatterns (R : X → Y → Prop) : Prop :=
  ∀ (V : Type) [Finite V] (C I : Set (Set V)),
    (∀ S ∈ C, S.Nonempty) → (∀ Z ∈ I, Z.ncard = 2) →
    (∀ S ∈ C, ∀ Z ∈ I, ¬ Z ⊆ S) →
    ∃ d : V → Y,
      (∀ S ∈ C, ∃ x, ∀ a ∈ S, R x (d a)) ∧
      (∀ Z ∈ I, ¬ ∃ x, ∀ a ∈ Z, R x (d a))

/-- Bailetti, Proposition 2.5, for k = 2. -/
theorem graphs_iff_patterns [Nonempty X] (R : X → Y → Prop) :
    AllFiniteGraphs R ↔ AllPositivePairPatterns R := by
  constructor
  · intro h V _ C I _ pair good
    let E (a b : V) := a ≠ b ∧ ({a,b} : Set V) ∉ I
    have symm (a b : V) (e : E a b) : E b a :=
      ⟨e.1.symm,by rw [Set.pair_comm]; exact e.2⟩
    obtain ⟨d,away,meet⟩ := h V E symm (fun _ e => e.1 rfl)
    refine ⟨d,?_,?_⟩
    · intro S hs
      apply meet
      intro a ha b hb ne
      exact ⟨ne,fun p => good S hs _ p (Set.insert_subset ha (Set.singleton_subset_iff.mpr hb))⟩
    · rintro Z hz ⟨x,hx⟩
      obtain ⟨a,b,ne,rfl⟩ := Set.ncard_eq_two.mp (pair Z hz)
      exact away a b ne (fun e => e.2 hz)
        ⟨x,hx a (Set.mem_insert ..),hx b (by simp)⟩
  · intro h V _ E _ _
    let C : Set (Set V) := {S | S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → E a b}
    let I : Set (Set V) := {Z | ∃ a b, a ≠ b ∧ ¬E a b ∧ Z = {a,b}}
    have pair (Z) (hz : Z ∈ I) : Z.ncard = 2 := by
      obtain ⟨a,b,ne,_,rfl⟩ := hz
      exact Set.ncard_pair ne
    have good (S) (hs : S ∈ C) (Z) (hz : Z ∈ I) : ¬ Z ⊆ S := by
      obtain ⟨a,b,ne,nab,rfl⟩ := hz
      exact fun sub => nab (hs.2 a (sub (Set.mem_insert ..)) b (sub (by simp)) ne)
    obtain ⟨d,meet,away⟩ := h V C I (fun _ hs => hs.1) pair good
    refine ⟨d,?_,?_⟩
    · rintro a b ne nab ⟨x,hx,hy⟩
      exact away {a,b} ⟨a,b,ne,nab,rfl⟩ ⟨x,by simp [hx,hy]⟩
    · intro S hs
      rcases S.eq_empty_or_nonempty with rfl|hn
      · exact ⟨Classical.arbitrary X,by simp⟩
      · exact meet S ⟨hn,hs⟩

/-- The finite graph version of positive maximality. -/
def PM₂ (T : L.Theory) : Prop :=
  ∃ (M : T.ModelType.{0,0,0}) (α β : Type) (_ : Finite α) (_ : Finite β)
    (φ : L.Formula (α ⊕ β)), AllFiniteGraphs (Holds (M := M) φ)

theorem pm₂_iff_positive_patterns :
    PM₂ T ↔ ∃ (M : T.ModelType.{0,0,0}) (α β : Type) (_ : Finite α) (_ : Finite β)
      (φ : L.Formula (α ⊕ β)), AllPositivePairPatterns (Holds (M := M) φ) := by
  unfold PM₂
  simp only [graphs_iff_patterns]

theorem AllFiniteGraphs.grid {R : X → Y → Prop} (h : AllFiniteGraphs R) (n : ℕ) :
    Grid R 2 n := by
  let V := Fin (n+1) × Fin (n+1)
  obtain ⟨d,away,meet⟩ := h V (fun a b => a.1 ≠ b.1)
    (fun _ _ h => h.symm) (fun _ h => h rfl)
  let j (i : ℕ) : Fin (n+1) := ⟨min i n,by omega⟩
  have fix (i : ℕ) (hi : i < n) : (j i).val = i := min_eq_left hi.le
  refine ⟨fun i k => d (j i,j k),?_,?_⟩
  · rintro i _ f hf hn ⟨x,hx⟩
    have ne : (j i,j (f 0)) ≠ (j i,j (f 1)) := by
      intro eq
      have e := congrArg (fun a : V => a.2.val) eq
      change (j (f 0)).val = (j (f 1)).val at e
      rw [fix _ (hn _),fix _ (hn _)] at e
      exact (hf (show (0 : Fin 2) < 1 by decide)).ne e
    exact away _ _ ne (fun h => h rfl) ⟨x,hx 0,hx 1⟩
  · intro f hf
    let S : Set V := {v | v.2.val = f v.1.val}
    have clique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a.1 ≠ b.1 := by
      intro a ha b hb ne eq
      exact ne (Prod.ext eq (Fin.ext ((show a.2.val = f a.1.val from ha).trans
        ((congrArg (fun i : Fin (n+1) => f i.val) eq).trans (Eq.symm hb)))))
    obtain ⟨x,hx⟩ := meet S clique
    exact ⟨x,fun i hi => hx _ (show (j (f i)).val = f (j i).val by rw [fix _ hi,fix _ (hf _ hi)])⟩

theorem PM₂.tp₂ (h : PM₂ T) : TP₂ T := by
  obtain ⟨M,_,_,_,_,φ,hφ⟩ := h
  exact (Fam.holds (M := M) φ).tp₂ le_rfl hφ.grid

theorem PM₂.three (h : PM₂ T) : CycleSOP T 3 := by
  obtain ⟨M,α,β,fa,fb,φ,hφ⟩ := h
  let R := Holds (M := M) φ
  let A (x : α → M) (p : β ⊕ β → M) := R x (p ∘ Sum.inl)
  let B (x : α → M) (p : β ⊕ β → M) := R x (p ∘ Sum.inr)
  have hr := Fam.holds (M := M) φ
  have ha : Fam L A := Fam.mk (hr.app Sum.inl (Sum.inr ∘ Sum.inl))
  have hb : Fam L B := Fam.mk (hr.app Sum.inl (Sum.inr ∘ Sum.inr))
  let Z := (α → M) × (β ⊕ β → M)
  apply crossing ha hb (fun z : Z => z.1) (fun z => z.2)
  intro n
  let V := Bool × Fin n
  let contains (a : V) (k : Fin n) := if a.1 then a.2 < k else k < a.2
  let E (a b : V) := a ≠ b ∧ ∃ k, contains a k ∧ contains b k
  obtain ⟨d,away,meet⟩ := hφ V E
    (by rintro a b ⟨ne,k,hk,gk⟩; exact ⟨ne.symm,k,gk,hk⟩) (fun _ e => e.1 rfl)
  choose x hx using fun k => meet {a | contains a k}
    (fun _ hu _ hv ne => ⟨ne,k,hu,hv⟩)
  let z (i : Fin n) : Z := (x i,Sum.elim (d (false,i)) (d (true,i)))
  have chain (i j : Fin n) (lt : i < j) : Cross A B (z i).1 (z i).2 (z j).1 (z j).2 := by
    refine ⟨hx i (false,j) lt,hx j (true,i) lt,?_⟩
    apply away (false,i) (true,j) (fun e => Bool.false_ne_true (congrArg Prod.fst e))
    rintro ⟨_,k,ki,jk⟩
    exact lt.asymm (lt_trans (show j < k from jk) (show k < i from ki))
  refine ⟨List.ofFn z,List.length_ofFn,?_⟩
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  rw [List.getElem_ofFn,List.getElem_ofFn]
  exact chain _ _ lt

theorem nsop_three_imp (h : ¬SOPn T 3) : ¬SOP T ∧ ¬PM₂ T :=
  ⟨fun hs => h (strict_three hs),fun hp => h hp.three⟩

end SimplicityViaCuts
end
