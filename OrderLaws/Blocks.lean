module
public import OrderLaws.Chains

/-! # Thinning a finite array simultaneously for rows and transversals -/
@[expose] public section
noncomputable section
namespace OrderLaws
open Diagram
open scoped Classical

variable {K L : Type} {n b k N : ℕ} {D : Diagram}

def Across (U : Fin b → Fin k → K → ℕ) :=
  ∀ i j, i ≠ j → ∀ x ∈ entries (U i), x ∈ entries (U j) → x ∈ root (U i)

def joinRows (U : Fin b → Fin N → K → ℕ) (j : Fin N) (a : Fin b × K) := U a.1 j a.2

def slot (i : Fin b) (j : Fin k) : Fin (b*k+3) :=
  ⟨i.val*k+j.val,by
    have h := Nat.mul_le_mul_right k i.isLt
    rw [Nat.succ_mul] at h
    omega⟩

theorem slot_mono (i : Fin b) : StrictMono (slot (k := k) i) := by
  intro a c hac
  exact Nat.add_lt_add_left hac _

theorem slot_lt {i j : Fin b} (h : i < j) (a c : Fin k) : slot i a < slot j c := by
  have e := Nat.mul_le_mul_right k h
  rw [Nat.succ_mul] at e
  change i.val*k+a.val < j.val*k+c.val
  omega

theorem slot_ne {i j : Fin b} (h : i ≠ j) (a c : Fin k) : slot i a ≠ slot j c := by
  rcases lt_or_gt_of_ne h with ht|ht
  · exact (slot_lt ht a c).ne
  · exact (slot_lt ht c a).ne'

theorem regular_blocks {U : Fin b → Fin N → K → ℕ}
    {s : Fin (b*k+3) → Fin N} (h : Pairs D n (joinRows U ∘ s)) :
    (∀ i, Uniform D n (U i ∘ s ∘ slot (k := k) i)) ∧
    (∀ i, Separate (U i ∘ s ∘ slot (k := k) i)) ∧
    Across (fun i => U i ∘ s ∘ slot (k := k) i) := by
  let a : Fin (b*k+3) := ⟨0,by omega⟩
  let c : Fin (b*k+3) := ⟨1,by omega⟩
  let d : Fin (b*k+3) := ⟨2,by omega⟩
  have ac : a < c := Nat.zero_lt_succ _
  have cd : c < d := by exact (show (1:ℕ) < 2 by decide)
  have un := h.uniform ac cd
  have sep := h.separate ac cd
  have share (i j : Fin b) (l m : Fin k) (hn : slot i l ≠ slot j m)
      (x : ℕ) (hx : x ∈ Set.range (U i (s (slot i l))))
      (hy : x ∈ Set.range (U j (s (slot j m)))) : x ∈ root (U i ∘ s ∘ slot (k := k) i) := by
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,he⟩ := hy
    have hr := sep _ _ hn _ ⟨(i,u),rfl⟩ ⟨(j,v),he⟩
    exact ⟨u,fun t => un.constant (i := slot i l) (a := (i,u)) hr (slot i t)⟩
  refine ⟨fun i => un.reindex (slot i) (Prod.mk i),?_,?_⟩
  · intro i l m hn
    exact share i i l m ((slot_mono i).injective.ne hn)
  · rintro i j hn x ⟨l,hx⟩ ⟨m,hy⟩
    exact share _ _ l m (slot_ne hn _ _) _ hx hy

theorem thin (K L : Type) [Finite K] [Finite L] (b k n : ℕ) :
    ∃ N : ℕ, ∀ (D : Diagram) (U : Fin b → Fin N → K → ℕ) (color : (Fin b → Fin N) → L),
    ∃ e : Fin b → Fin k → Fin N, (∀ i, StrictMono (e i)) ∧
      (∀ f g : Fin b → Fin k, color (fun i => e i (f i)) = color (fun i => e i (g i))) ∧
      (∀ i, Uniform D n (U i ∘ e i)) ∧ (∀ i, Separate (U i ∘ e i)) ∧
      Across (fun i => U i ∘ e i) := by
  let J := Fin b × K
  obtain ⟨M,second⟩ := Ramsey.pairs (Profile (J ⊕ J) n) (b*k+3)
  obtain ⟨N,first⟩ := Ramsey.finite L b M
  refine ⟨N,?_⟩
  intro D U color
  obtain ⟨s,z,hs,hz⟩ := first color
  let V := joinRows U ∘ s
  obtain ⟨t,w,ht,hw⟩ := second (fun i j => profile D n (Sum.elim (V i) (V j)))
  have hom : Pairs D n (joinRows U ∘ (s ∘ t)) :=
    fun _ _ _ _ h g => (hw _ _ h).trans (hw _ _ g).symm
  let e (i : Fin b) := s ∘ t ∘ slot (k := k) i
  refine ⟨e,fun i => hs.comp (ht.comp (slot_mono _)),?_, regular_blocks hom⟩
  have eq (f : Fin b → Fin k) : color (fun i => e i (f i)) = z :=
    hz (fun i => t (slot i (f i))) (fun _ _ h => ht (slot_lt h _ _))
  exact fun f g => (eq f).trans (eq g).symm

end OrderLaws
end
end
