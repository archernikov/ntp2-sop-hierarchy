module
public import Cuts.ChainType

/-!
Finite approximations of an increasing chain of sections. If b
satisfies the next approximation on one block, it satisfies the
current one on every later block. Compactness is needed at just one
pair of positions. Indiscernibility gives the other pairs.
-/
namespace SimplicityViaCuts
@[expose] public section
variable {X I : Type} {R : X → X → Prop} {A : Set X} {c : ℚ → ℚ → X}

def Matches (R : X → X → Prop) (A : Set X) (x y : X) (Y Z : ℚ → X) :=
  ∀ P, Test R A P → (P x Y ↔ P y Z)

theorem BlockInd.move [Countable A] [Countable I] (hi : BlockInd R A c)
    (sat : Full R) {f g : I → ℚ} (h : Shape f g) (x : X) :
    ∃ y, ∀ i, Matches R A x y (c (f i)) (c (g i)) := by
  obtain ⟨y,hy⟩ := sat.move (hi _ _ h) x
  exact ⟨y,fun i _ hp => hy.test hp (Prod.mk i)⟩

theorem BlockInd.pair [Countable A] (hi : BlockInd R A c)
    (sat : Full R) {i j u v : ℚ} (hij : i < j) (huv : u < v) (x : X) :
    ∃ y, Matches R A x y (c i) (c u) ∧ Matches R A x y (c j) (c v) := by
  let f := fun b : Bool => if b then j else i
  let g := fun b : Bool => if b then v else u
  have he : Shape f g := by
    rintro (_|_) (_|_) <;> simp [f,g,hij,huv,hij.not_gt,huv.not_gt]
  obtain ⟨y,hy⟩ := BlockInd.move hi sat he x
  exact ⟨y,hy false,hy true⟩

structure Ladder (R : X → X → Prop) where
  A : Set X
  base : A.Countable
  c : ℚ → ℚ → X
  ind : BlockInd R A c
  p : ℕ → X → (ℚ → X) → Prop
  test : ∀ i, Test R A (p i)
  down : ∀ i x a, p (i+1) x a → p i x a
  push : ∀ i u v, u < v → ∀ x, p (i+1) x (c u) → p i x (c v)
  gap : ∀ u v, u < v → ∃ x, (∀ i, p i x (c v)) ∧ ¬ p 0 x (c u)

namespace ChainType
variable (C : ChainType R)

def part (u : Finset C.D) (x : X) (Y : ℚ → X) := ∀ d ∈ u, C.p d x Y

theorem part_test (u : Finset C.D) : Test R C.A (C.part u) := by
  refine (Over.list (S := fun (a : Unit ⊕ ℚ → X) d => C.p d (a (.inl ())) (a ∘ Sum.inr))
    u.toList (fun d _ => C.test d)).congr fun a => ?_
  simp [part]

theorem next (sat : Full R) (u : Finset C.D) :
    ∃ v : Finset C.D, u ⊆ v ∧ ∀ i j, i < j → ∀ x, C.part v x (C.c i) → C.part u x (C.c j) := by
  classical
  have : Countable C.D := C.count
  have : Countable C.A := C.base
  let P d x := C.p d x (C.c 0)
  let Q (_ : Unit) (x : X) := ¬ C.part u x (C.c 1)
  obtain ⟨v,w,hv⟩ := sat.conflict P Q
    (fun d => (C.test d).unary _) (fun _ => (C.part_test u).not.unary _)
    (fun x hp hq => hq () (fun d _ => C.up 0 1 zero_lt_one x hp d))
  refine ⟨u ∪ v,Finset.subset_union_left,?_⟩
  intro i j hij x h
  obtain ⟨y,hi,hj⟩ := BlockInd.pair C.ind sat hij zero_lt_one x
  apply (hj _ (C.part_test u)).mpr
  by_contra hy
  exact hv y (fun d hd => (hi _ (C.test d)).mp (h d (Finset.mem_union_right _ hd)))
    (fun _ _ => hy)

include C in
theorem ladder (sat : Full R) : Nonempty (Ladder R) := by
  choose f h₁ h₂ using C.next sat
  let a : ℕ → Finset C.D := Nat.rec {C.seed} (fun _ u => f u)
  refine ⟨C.A,C.base,C.c,C.ind,fun n => C.part (a n),fun n => C.part_test _,
    fun n x Y h d hd => h d (h₁ (a n) hd),fun n => h₂ (a n),?_⟩
  intro i j hij
  obtain ⟨x,hx,hn⟩ := C.gap i j hij
  exact ⟨x,fun _ d _ => hx d,fun h => hn (h _ (Finset.mem_singleton_self _))⟩

end ChainType
namespace Ladder
variable (H : Ladder R)

theorem lower {i j : ℕ} (h : i ≤ j) {x : X} {Y : ℚ → X} :
    H.p j x Y → H.p i x Y := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun e => ih (H.down _ _ _ e)

end Ladder
end
end SimplicityViaCuts
