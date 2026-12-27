module
public import Effective.Matching
public import OrderLaws.Nearby

/-!
# Values of bounded terms

Use all terms of depth at most m and symbol levels strictly below k.
A number strictly greater than k bounds the size of this set of values
for an assignment to r+1 variables.
-/
@[expose] public section
namespace OrderLaws.Effective
open Diagram

def boundedWords (k m : ℕ) : List Word :=
  (sequences k m).filter fun w => w.all fun a => decide (a.1 < k)

theorem boundedWords_iff {w k m} : w ∈ boundedWords k m ↔ w ∈ words k m := by
  have len {v d} (h : v ∈ sequences k d) : v.length ≤ d := by
    induction d generalizing v with
    | zero =>
      have eq : v = [] := List.mem_singleton.mp h
      rw [eq]; exact le_rfl
    | succ d ih =>
      rcases List.mem_cons.mp h with rfl|h
      · exact Nat.zero_le _
      obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
      exact Nat.succ_le_succ (ih hu)
  simp only [boundedWords,List.mem_filter,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h => ⟨len h.1,h.2⟩, fun h =>
    ⟨sequences_complete (words_mono (Nat.le_succ _) le_rfl h),h.2⟩⟩

def bound (k r : ℕ) := k + (r+1) * (boundedWords k k).length + 1

theorem lt_bound (k r : ℕ) : k < bound k r := by unfold bound; omega

theorem size_le (D : Diagram) {r} (v : Fin (r+1) → ℕ) (k) :
    (D.ball k k (Set.range v)).ncard ≤ bound k r := by
  classical
  have hw : words k k = ((boundedWords k k).toFinset : Set Word) := by
    ext w; simp only [Finset.mem_coe,List.mem_toFinset,boundedWords_iff]
  refine (D.ball_size k k (Set.finite_range _)).trans ?_
  have hr : (Set.range v).ncard ≤ r+1 := (range_bound _).trans_eq (Nat.card_fin _)
  rw [hw,Set.ncard_coe_finset]
  exact (Nat.mul_le_mul hr (List.toFinset_card_le _)).trans
    ((Nat.le_add_left _ _).trans (Nat.le_succ _))

def Table.value (T : Table) (x : ℕ) : Word → ℕ
  | [] => x
  | a :: w => T.fn (a,T.value x w)

theorem Table.value_eq (T : Table) (x : ℕ) (w : Word) :
    T.value x w = T.diagram.eval x w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [value,ih]; rfl

def Table.values {r} (T : Table) (k m : ℕ) (v : Fin r → ℕ) : List ℕ :=
  (List.finRange r).flatMap fun i => (boundedWords k m).map (T.value (v i))

theorem Table.values_eq {r} (T : Table) (k m : ℕ) (v : Fin r → ℕ) :
    elements (T.values k m v) = T.diagram.ball k m (Set.range v) := by
  ext x
  simp only [mem_elements,values,List.mem_flatMap,List.mem_finRange,true_and,
    List.mem_map,boundedWords_iff,value_eq]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,⟨i,rfl⟩,h⟩
  · rintro ⟨_,⟨i,rfl⟩,h⟩
    exact ⟨i,h⟩

theorem Table.shorter {k m r} {T : Table} {D : Diagram} {v : Fin r → ℕ}
    (h : T.diagram.Near D k (Set.range v)) (hm : m ≤ k) :
    elements (T.values k m v) = D.ball k m (Set.range v) := by
  rw [values_eq]
  ext x
  constructor
  · rintro ⟨b,hb,w,hw,rfl⟩
    exact ⟨b,hb,w,hw,h.terms b hb w (words_mono le_rfl hm hw)⟩
  · rintro ⟨b,hb,w,hw,rfl⟩
    exact ⟨b,hb,w,hw,(h.terms b hb w (words_mono le_rfl hm hw)).symm⟩

theorem within_domain {C : Set ℕ} {n} (hf : C.Finite) (hs : C.ncard ≤ n) :
    ∃ p : Perm, C ⊆ p '' domain n := by
  let := hf.fintype
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ↥C) (β := Fin n)
    (by rw [Fintype.card_fin,card_set]; exact hs)
  obtain ⟨p,e⟩ := Equiv.Perm.exists_extending_pair (fun z => (f z).val) Subtype.val
    (Fin.val_injective.comp f.injective) (Subtype.val_injective (p := (· ∈ C)))
  exact ⟨p,fun x hx => ⟨(f ⟨x,hx⟩).val,mem_domain.mpr (Fin.isLt _),e ⟨x,hx⟩⟩⟩

theorem transport_ball {r} {D : Diagram} {p : Perm} {v : Fin r → ℕ} (k m : ℕ) :
    p '' (D.pull p).ball k m (Set.range v) = D.ball k m (Set.range (p ∘ v)) := by
  ext y
  constructor
  · rintro ⟨_,⟨_,⟨i,rfl⟩,w,hw,rfl⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,w,hw,(D.pull_eval _ _ _).symm⟩
  · rintro ⟨_,⟨i,rfl⟩,w,hw,rfl⟩
    exact ⟨_,⟨_,⟨i,rfl⟩,w,hw,rfl⟩,D.pull_eval _ _ _⟩

end OrderLaws.Effective
end
