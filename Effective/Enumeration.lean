module
public import OrderLaws.Rules
public import OrderLaws.Paths
public import Mathlib.Data.Fintype.Pi

/-!
# Finite enumerations

Throughout the decision procedure finite sets are presented by lists.
The enumerations may contain repetitions. None of the executable
definitions use a choice of enumeration of a finite set.
-/
@[expose] public section
namespace OrderLaws.Effective

variable {ι β : Type}

def maps [DecidableEq ι] (keys : List ι) (vals : List β) (d : β) : List (ι → β) :=
  match keys with
  | [] => [fun _ => d]
  | k :: s => (maps s vals d).flatMap fun f =>
      vals.map fun b x => if x = k then b else f x

theorem maps_complete [DecidableEq ι] (s : List ι) (v : List β) (d : β)
    (f : ι → β) (h : ∀ i ∈ s, f i ∈ v) :
    ∃ g ∈ maps s v d, ∀ i ∈ s, g i = f i := by
  induction s with
  | nil => exact ⟨fun _ => d,by simp [maps],by simp⟩
  | cons k s ih =>
    obtain ⟨g,hg,e⟩ := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    refine ⟨_,List.mem_flatMap.mpr ⟨g,hg,
      List.mem_map.mpr ⟨f k,h k (List.mem_cons_self ..),rfl⟩⟩,?_⟩
    intro i hi
    split
    next a => rw [a]
    next a => exact e i ((List.mem_cons.mp hi).resolve_left a)

def vectors (v : List β) : (n : ℕ) → List (Fin n → β)
  | 0 => [Fin.elim0]
  | n+1 => (vectors v n).flatMap fun xs => v.map fun y => Fin.cons y xs

theorem mem_vectors {n : ℕ} {v : List β} {f : Fin n → β} :
    f ∈ vectors v n ↔ ∀ i, f i ∈ v := by
  induction n with
  | zero =>
    have e : f = Fin.elim0 := funext fun i => Fin.elim0 i
    exact iff_of_true (by simp [vectors,e]) fun i => Fin.elim0 i
  | succ n ih =>
    rw [vectors,List.mem_flatMap]
    constructor
    · rintro ⟨xs,hx,h⟩
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      intro i
      cases i using Fin.cases with
      | zero => simpa
      | succ j => simpa using ih.mp hx j
    · intro h
      refine ⟨Fin.tail f, ih.mpr (fun i => h i.succ),List.mem_map.mpr ⟨f 0,h 0,?_⟩⟩
      exact Fin.cons_self_tail _

def choices (l : List ℕ) : List (List ℕ) :=
  (maps l [true,false] false).map (fun q => l.filter q)

def elements (l : List ℕ) : Set ℕ := {x | x ∈ l}

theorem mem_elements {x l} : x ∈ elements l ↔ x ∈ l := Iff.rfl

theorem elements_fin (l : List ℕ) : elements l = (l.toFinset : Set ℕ) := by
  ext i
  simp [elements]

theorem elements_finite (l : List ℕ) : (elements l).Finite :=
  (elements_fin l).symm ▸ l.toFinset.finite_toSet

theorem elements_size (l : List ℕ) : (elements l).ncard = l.toFinset.card := by
  rw [elements_fin,Set.ncard_coe_finset]

def domain (n : ℕ) := elements (List.range n)

@[simp] theorem mem_domain {x n} : x ∈ domain n ↔ x < n := List.mem_range

theorem size_domain (n) : (domain n).ncard = n := by
  rw [domain, elements_size, List.toFinset_card_of_nodup List.nodup_range,List.length_range]

theorem choices_subset {s l} (h : s ∈ choices l) : elements s ⊆ elements l := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  exact fun _ hx => (List.mem_filter.mp hx).1

theorem choices_complete {S : Set ℕ} {l : List ℕ} (h : S ⊆ elements l) :
    ∃ s ∈ choices l, elements s = S := by
  classical
  obtain ⟨q,hq,e⟩ := maps_complete l [true,false] false (fun x => decide (x ∈ S))
    (by intro x _; cases (decide (x ∈ S)) <;> simp)
  refine ⟨l.filter q,List.mem_map.mpr ⟨q,hq,rfl⟩,?_⟩
  ext i
  rw [mem_elements,List.mem_filter]
  constructor
  · rintro ⟨hi,hq'⟩
    rw [e i hi] at hq'
    exact of_decide_eq_true hq'
  · intro hi
    exact ⟨h hi,(e i (h hi)).trans (decide_eq_true hi)⟩

def ops (n : ℕ) : List Op :=
  (List.range (n+1)).flatMap fun i => (List.finRange i).map (fun j => ⟨i,j⟩)

@[simp] theorem mem_ops {a : Op} {n} : a ∈ ops n ↔ a.1 ≤ n := by
  constructor
  · intro h
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact Nat.le_of_lt_succ (List.mem_range.mp hi)
  · intro h
    exact List.mem_flatMap.mpr ⟨a.1,List.mem_range.mpr (Nat.lt_succ_of_le h),
      List.mem_map.mpr ⟨a.2,List.mem_finRange _,rfl⟩⟩

def sequences (n : ℕ) : ℕ → List Word
  | 0 => [[]]
  | m+1 => [] :: (sequences n m).flatMap (fun w => (ops n).map (· :: w))

theorem sequences_complete {n m} {w : Word} (h : w ∈ words (n+1) m) :
    w ∈ sequences n m := by
  induction m generalizing w with
  | zero =>
    have e := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h.1)
    simp [e,sequences]
  | succ m ih =>
    cases w with
    | nil => exact List.mem_cons_self ..
    | cons a w =>
      have hw : w ∈ words (n+1) m :=
        ⟨Nat.le_of_succ_le_succ h.1,(tail_word h).2⟩
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨w,ih hw,
        List.mem_map.mpr ⟨a,mem_ops.mpr (Nat.le_of_lt_succ (h.2 a (List.mem_cons_self ..))),rfl⟩⟩)

end OrderLaws.Effective
end
