module
public import Cuts.Geometry

/-!
Finite positive incidence requirements. A cut may have an empty side.
The variable realizing it has the same sort as a point of the sequence.
-/
open Filter
namespace SimplicityViaCuts
@[expose] public section
variable {X I J : Type} {R : X → X → Prop} {A B : Set X}
    {c d : ℚ → X} {P Q : X → Prop}

def Chain (R : X → X → Prop) (c : ℚ → X) := ∀ i j, i < j → R (c i) (c j)

def Unary (R : X → X → Prop) (A : Set X) (P : X → Prop) :=
  Over R A (fun v : Unit → X => P (v ()))

theorem Unary.atCoord (h : Unary R A P) (i : I) :
    Over R A (fun v => P (v i)) := Over.comp h (fun _ => i)

theorem Unary.mono (h : Unary R A P) (e : A ⊆ B) : Unary R B P := Over.mono h e

theorem Unary.and (h : Unary R A P) (g : Unary R A Q) :
    Unary R A (fun x => P x ∧ Q x) := Over.and h g

theorem Unary.uniform {L : FirstOrder.Language.{0,0}} {M α : Type}
    [L.Structure M] [Finite α] [Nonempty M]
    {E : (α → M) → (α → M) → Prop} {B : Set (α → M)} {P : (α → M) → Prop}
    (h : Unary E B P) (hE : Fam L E) (Y : Type) :
    Uniform L (fun x (_ : Y) => P x) := by
  have ht : Test E B (fun x (_ : Empty → α → M) => P x) := h.atCoord (Sum.inl ())
  exact (ht.uniform hE).pull (fun _ : Y => Empty.elim)

def Cut (R : X → X → Prop) (a : I → X) (l r : List I) (x : X) :=
  (∀ i ∈ l, R (a i) x) ∧ (∀ i ∈ r, R x (a i))

def Fills (R : X → X → Prop) (c : ℚ → X) (P : X → Prop) :=
  ∀ l r, Inc (l ++ r) → ∃ x, P x ∧ Cut R c l r x

theorem cut_def (R : X → X → Prop) {a : (J → X) → I → X} {f : (J → X) → X}
    (l r : List I) (ha : ∀ i, Coord A (fun v => a v i)) (hf : Coord A f) :
    Over R A (fun v => Cut R (a v) l r (f v)) :=
  (Over.list (S := fun v i => R (a v i) (f v)) l
    fun i _ => Over.atom R (ha i) hf).and
  (Over.list (S := fun v i => R (f v) (a v i)) r
    fun i _ => Over.atom R hf (ha i))

theorem cut_map (R : X → X → Prop) (a : J → X) (f : I → J) (l r : List I) (x : X) :
    Cut R a (l.map f) (r.map f) x ↔ Cut R (a ∘ f) l r x := by
  simp [Cut]

theorem Fills.mono (h : Fills R c P) (e : ∀ x, P x → Q x) : Fills R c Q := by
  intro l r h'
  obtain ⟨x,hx,hc⟩ := h l r h'
  exact ⟨x,e _ hx,hc⟩

theorem Fills.nonempty (h : Fills R c P) : ∃ x, P x := by
  obtain ⟨x,hx,_⟩ := h [] [] (by simp)
  exact ⟨x,hx⟩

theorem Fills.move (h : Fills R c P) (he : Same R A c d) (hp : Unary R A P) :
    Fills R d P := by
  intro l r hi
  refine (he (fun v => ∃ x, P x ∧ Cut R v l r x) ?_).mp (h l r hi)
  apply Over.ex
  exact (hp.atCoord (Sum.inr ())).and
    (cut_def R l r (fun i => Coord.var _ (Sum.inl i)) (Coord.var _ (Sum.inr ())))

theorem Fills.reindex (h : Fills R c P) {f : ℚ → ℚ} (hf : StrictMono f) :
    Fills R (c ∘ f) P := by
  intro l r hi
  have hl := inc_map hi hf
  rw [List.map_append] at hl
  obtain ⟨x,hx,hy⟩ := h _ _ hl
  exact ⟨x,hx,(cut_map _ _ _ _ _ _).mp hy⟩

theorem chain_same (h : Chain R c) (he : Same R A c d) : Chain R d :=
  fun i j hij => (he _ (Over.atom R (Coord.var A i) (Coord.var A j))).mp (h _ _ hij)

theorem between_lists {l r : List ℚ} (h : Before l r) :
    ∃ q, (∀ i ∈ l, i < q) ∧ (∀ i ∈ r, q < i) := by
  obtain ⟨q,hq,hq'⟩ := Order.exists_between_finsets l.toFinset r.toFinset
    (by simpa [Before] using h)
  exact ⟨q,by simpa using hq,by simpa using hq'⟩

theorem Chain.fills (h : Chain R c) : Fills R c (fun _ => True) := by
  intro l r hi
  obtain ⟨q,hq,hr⟩ := between_lists (inc_append.mp hi).2.2
  exact ⟨c q,trivial,fun i u => h i q (hq i u),fun i u => h q i (hr i u)⟩

theorem ind_chain (h : Full R) (a : ℕ → X) (ha : ∀ i j, i < j → R (a i) (a j)) :
    ∃ c : ℚ → X, Ind R ∅ c ∧ Chain R c := by
  obtain ⟨c,hc,he⟩ := h.ind (I := ℚ) ∅ a
  exact ⟨c,hc,fun i j hi => (he _ (Over.atom R (Coord.var _ i)
    (Coord.var _ j))).mpr ((EM.increasing hi).mono fun _ hv => ha _ _ hv)⟩

/-- Each entry of the auxiliary array is a pair of finite lists. -/
structure Box (X : Type) where
  left : List X
  right : List X

namespace Box

def sat (R : X → X → Prop) (b : Box X) (x : X) := Cut R id b.left b.right x

def base (b : Box X) : Set X := {x | x ∈ b.left ∨ x ∈ b.right}

theorem finite (b : Box X) : b.base.Finite :=
  (List.finite_toSet b.left).union (List.finite_toSet b.right)

theorem unary (R : X → X → Prop) {b : Box X} (hb : b.base ⊆ A) :
    Unary R A (sat R b) := by
  refine (Over.list (S := fun v i => R i (v ())) b.left
    (fun i hi => Over.atom R (Coord.param (hb (Or.inl hi))) (Coord.var _ ()))).and ?_
  exact Over.list (S := fun v i => R (v ()) i) b.right
    (fun i hi => Over.atom R (Coord.var _ ()) (Coord.param (hb (Or.inr hi))))

theorem uniform {L : FirstOrder.Language.{0,0}} {M α : Type} {Y : Type}
    [L.Structure M] [Finite α] [Nonempty M]
    {E : (α → M) → (α → M) → Prop} (hE : Fam L E)
    {b : Y → Box (α → M)} {l r : ℕ}
    (hlen : ∀ y, (b y).left.length = l ∧ (b y).right.length = r) :
    Uniform L (fun x y => sat E (b y) x) := by
  let t (x : α → M) (v : Fin l ⊕ Fin r → α → M) :=
    (∀ i, E (v (Sum.inl i)) x) ∧ (∀ j, E x (v (Sum.inr j)))
  have ht : Test E ∅ t :=
    (Over.all fun i : Fin l => Over.atom E (Coord.var ∅ (Sum.inr (Sum.inl i))) (Coord.var ∅ (Sum.inl ()))).and
      (Over.all fun j : Fin r => Over.atom E (Coord.var ∅ (Sum.inl ())) (Coord.var ∅ (Sum.inr (Sum.inr j))))
  let p (y : Y) := Sum.elim (pack l (b y).left) (pack r (b y).right)
  exact ((ht.uniform hE).pull p).congr fun x y => and_congr
    (pack_iff (hlen y).1 (fun a => E a x)) (pack_iff (hlen y).2 (E x))

end Box
end
end SimplicityViaCuts
