module
public import OrderLaws.Statistics

/-! # Constant coordinates and disjoint moving coordinates in finite rows -/
@[expose] public section
noncomputable section
namespace OrderLaws

variable {I J K L : Type} {D : Diagram} {n : ℕ} {U : I → K → ℕ}

def root (U : I → K → ℕ) : Set ℕ := {x | ∃ a, ∀ i, U i a = x}

def entries (U : I → K → ℕ) : Set ℕ := {x | ∃ i, x ∈ Set.range (U i)}

theorem root_sub (U : I → K → ℕ) (i : I) : root U ⊆ Set.range (U i) := by
  rintro x ⟨a,ha⟩
  exact ⟨a,ha i⟩

theorem entries_sub (U : I → K → ℕ) (i : I) : Set.range (U i) ⊆ entries U :=
  fun _ hx => ⟨i,hx⟩

theorem entries_size [Finite I] [Finite K] (U : I → K → ℕ) :
    (entries U).ncard ≤ Nat.card I * Nat.card K := by
  have e : entries U = Set.range (fun p : I × K => U p.1 p.2) := by
    ext
    constructor
    · rintro ⟨i,j,rfl⟩
      exact ⟨(i,j),rfl⟩
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨i,j,rfl⟩
  rw [e,← Nat.card_prod]
  exact range_bound _

theorem entries_finite [Finite I] [Finite K] (U : I → K → ℕ) : (entries U).Finite := by
  apply (Set.finite_range (fun p : I × K => U p.1 p.2)).subset
  rintro _ ⟨i,j,rfl⟩
  exact ⟨(i,j),rfl⟩

theorem entries_mono (U : I → K → ℕ) (f : J → I) : entries (U ∘ f) ⊆ entries U :=
  fun _ h => ⟨f h.choose,h.choose_spec⟩

def Uniform (D : Diagram) (n : ℕ) (U : I → K → ℕ) :=
  ∀ i j, profile D n (U i) = profile D n (U j)

def Pairs [LT I] (D : Diagram) (n : ℕ) (U : I → K → ℕ) :=
  ∀ i j a b, i < j → a < b →
    profile D n (Sum.elim (U i) (U j)) = profile D n (Sum.elim (U a) (U b))

def Separate (U : I → K → ℕ) :=
  ∀ i j, i ≠ j → ∀ x, x ∈ Set.range (U i) → x ∈ Set.range (U j) → x ∈ root U

def Avoids (U : I → K → ℕ) (W : Set ℕ) :=
  ∀ x ∈ entries U, x ∈ W → x ∈ root U

theorem Uniform.constant (h : Uniform D n U) {i : I} {a} (hr : U i a ∈ root U)
    (j : I) : U j a = U i a := by
  obtain ⟨b,hb⟩ := hr
  exact (((Eqs.same (profile_eqs (h i j)) b a).mp (hb i)).symm).trans (hb j)

theorem Uniform.reindex (h : Uniform D n U) (f : J → I) (g : L → K) :
    Uniform D n (fun j => U (f j) ∘ g) := fun j l => profile_reindex (h (f j) (f l)) g

theorem Uniform.select (h : Uniform D n U) (f : J → I) :
    Uniform D n (U ∘ f) := fun _ _ => h _ _

theorem Pairs.uniform [LinearOrder I] (h : Pairs D n U) {a b c : I}
    (hab : a < b) (hbc : b < c) : Uniform D n U := by
  have e (i : I) : profile D n (U i) = profile D n (U b) := by
    rcases lt_or_ge i b with hi|hi
    · exact profile_reindex (h i b b c hi hbc) Sum.inl
    · exact profile_reindex (h a i a b (hab.trans_le hi) hab) Sum.inr
  exact fun i j => (e i).trans (e j).symm

theorem Pairs.separate [LinearOrder I] (h : Pairs D n U) {a b c : I}
    (hab : a < b) (hbc : b < c) : Separate U := by
  have un := h.uniform hab hbc
  have forward (i j : I) (hij : i < j) (x : ℕ) (hi : x ∈ Set.range (U i))
      (hj : x ∈ Set.range (U j)) : x ∈ root U := by
    obtain ⟨r,rfl⟩ := hi
    obtain ⟨s,hs⟩ := hj
    have cross (l m) (hm : l < m) : U l r = U m s :=
      (Eqs.same (profile_eqs (h i j l m hij hm)) (.inl r) (.inr s)).mp hs.symm
    have e : U b r = U b s :=
      (cross b c hbc).trans ((cross a c (hab.trans hbc)).symm.trans (cross a b hab))
    have same (l) := (Eqs.same (profile_eqs (un b l)) r s).mp e
    refine ⟨r,?_⟩
    intro l
    rcases lt_trichotomy l i with hl|rfl|hl
    · exact (cross _ _ hl).trans (same i).symm
    · rfl
    · exact (same l).trans (cross _ _ hl).symm
  intro i j ne x hi hj
  rcases lt_or_gt_of_ne ne with hij|hij
  · exact forward i j hij x hi hj
  · exact forward j i hij x hj hi

theorem Separate.select (h : Separate U) {f : J → I} (hf : Function.Injective f) :
    Separate (U ∘ f) := by
  intro i j ne x hi hj
  obtain ⟨a,ha⟩ := h _ _ (hf.ne ne) x hi hj
  exact ⟨a,fun l => ha _⟩

theorem Avoids.select {W} (h : Avoids U W) (f : J → I) : Avoids (U ∘ f) W := by
  intro x hx hw
  obtain ⟨a,ha⟩ := h x (entries_mono U f hx) hw
  exact ⟨a,fun _ => ha _⟩

end OrderLaws
end
end
