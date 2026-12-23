module
public import Cuts.Formula
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
The ultrapower and diagonal witness construction below are adapted
from Kueker/Saturated.lean, *Finite multiplicity and Kueker's conjecture*
(Artem Chernikov, Yatir Halevi and Itay Kaplan, Apache-2.0).
Here we realize a countable family of conditions over arbitrary
parameters, without a countability assumption on the language.
-/

open FirstOrder FirstOrder.Language Filter
namespace SimplicityViaCuts
@[expose] public section

variable {L : Language.{0,0}} {M : Type} [L.Structure M] {ι α β δ : Type}
abbrev OmegaPower (M : Type) := (hyperfilter ℕ).toFilter.Product (fun _ => M)

noncomputable def diagonalEmbedding [Nonempty M] (L : Language.{0,0}) [L.Structure M] :
    M ↪ₑ[L] OmegaPower M where
  toFun x := ((fun _ : ℕ => x) : OmegaPower M)
  map_formula' := @fun _ φ x =>
    (Ultraproduct.realize_formula_cast (M := fun _ => M) (u := hyperfilter ℕ) φ
      (fun i _ => x i)).trans (eventually_const (p := φ.Realize x)
        (f := (hyperfilter ℕ).toFilter))

/-- Choose in factor i a witness for the longest consistent initial
segment of the list among those of length at most i. -/
theorem diagonal_witness {D V : Type} [Countable D] [Nonempty V]
    (R : D → ℕ → V → Prop)
    (h : ∀ F : Finset D, ∀ᶠ i in (hyperfilter ℕ).toFilter, ∃ a, ∀ j ∈ F, R j i a) :
    ∃ a : ℕ → V, ∀ j, ∀ᶠ i in (hyperfilter ℕ).toFilter, R j i (a i) := by
  classical
  rcases isEmpty_or_nonempty D with hD|hD
  · exact ⟨fun _ => Classical.arbitrary V,fun j => isEmptyElim j⟩
  obtain ⟨e,he⟩ := exists_surjective_nat D
  let F (n : ℕ) := (Finset.range n).image e
  let P (i n : ℕ) := ∃ a, ∀ j ∈ F n, R j i a
  let n (i : ℕ) := Nat.findGreatest (P i) i
  have hp (i : ℕ) : P i (n i) := by
    apply Nat.findGreatest_spec (Nat.zero_le i)
    exact ⟨Classical.arbitrary V,by simp [F]⟩
  choose a ha using hp
  refine ⟨a,?_⟩
  intro j
  obtain ⟨k,rfl⟩ := he j
  have he' := (eventually_ge_atTop (k+1)).filter_mono Nat.hyperfilter_le_atTop
  apply (he'.and (h (F (k+1)))).mono
  intro i hi
  have hl : k+1 ≤ n i := Nat.le_findGreatest hi.1 hi.2
  exact ha i _ (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hl,rfl⟩)

theorem omega_reps (p : α → OmegaPower M) :
    ∃ r : α → ℕ → M, (fun i => (r i : OmegaPower M)) = p := by
  choose r hr using fun j => Quotient.exists_rep
    (s := (hyperfilter ℕ).toFilter.productSetoid (fun _ => M)) (p j)
  exact ⟨r,funext hr⟩

theorem omega_los [Nonempty M] (φ : L.Formula (α ⊕ β))
    (p : α → ℕ → M) (b : β → ℕ → M) :
    φ.Realize (M := OmegaPower M)
        (Sum.elim (fun j => (p j : OmegaPower M)) (fun j => (b j : OmegaPower M))) ↔
      ∀ᶠ i in (hyperfilter ℕ).toFilter,
        φ.Realize (Sum.elim (fun j => p j i) (fun j => b j i)) := by
  have he : Sum.elim (γ := OmegaPower M) (fun j => (p j : OmegaPower M)) (fun j => (b j : OmegaPower M))
      = fun j => ((Sum.elim p b j : ℕ → M) : OmegaPower M) := by
    funext j
    cases j <;> rfl
  have he' (i : ℕ) : (fun j => Sum.elim p b j i) =
      Sum.elim (fun j => p j i) (fun j => b j i) := by
    funext j
    cases j <;> rfl
  rw [he]
  have h := Ultraproduct.realize_formula_cast (M := fun _ => M)
    (u := hyperfilter ℕ) φ (Sum.elim p b)
  simp only [he'] at h
  exact h

def WithParams (L : Language.{0,0}) {M ι : Type} [L.Structure M]
    (P : (ι → M) → Prop) : Prop :=
  ∃ φ : L.Formula (M ⊕ ι), ∀ v, φ.Realize (Sum.elim id v) ↔ P v

theorem Def.params {P : (α → M) → Prop} (h : Def L P) (c : α → M ⊕ ι) :
    WithParams L (fun v => P (Sum.elim id v ∘ c)) := by
  obtain ⟨φ,hφ⟩ := h.comp c
  exact ⟨φ,fun v => hφ _⟩

theorem Def.withParams {P : (α → M) → Prop} (h : Def L P) : WithParams L P :=
  h.params Sum.inr

def CountSat (L : Language.{0,0}) (M : Type) [L.Structure M] : Prop :=
  ∀ {δ ι : Type} [Countable δ] (P : δ → (ι → M) → Prop),
    (∀ d, WithParams L (P d)) →
    (∀ s : Finset δ, ∃ v, ∀ d ∈ s, P d v) → ∃ v, ∀ d, P d v

theorem power_sat [Nonempty M] : CountSat L (OmegaPower M) := by
  intro δ ι _ P hP hf
  choose φ hφ using hP
  obtain ⟨r,hr⟩ := omega_reps (id : OmegaPower M → OmegaPower M)
  let R : δ → ℕ → (ι → M) → Prop :=
    fun d i a => (φ d).Realize (Sum.elim (fun j => r j i) a)
  have hR : ∀ F : Finset δ, ∀ᶠ i in (hyperfilter ℕ).toFilter, ∃ a, ∀ j ∈ F, R j i a := by
    intro F
    obtain ⟨b,hb⟩ := hf F
    obtain ⟨v,rfl⟩ := omega_reps b
    have hall : ∀ᶠ i in (hyperfilter ℕ).toFilter, ∀ j : F, R j.val i (fun k => v k i) := by
      apply eventually_all.mpr
      intro j
      apply (omega_los (φ j.val) r v).mp
      rw [hr]
      exact (hφ _ _).mpr (hb _ j.property)
    exact hall.mono fun i hi => ⟨fun k => v k i,fun j hj => hi ⟨j,hj⟩⟩
  obtain ⟨v,hv⟩ := diagonal_witness R hR
  refine ⟨fun j => ((fun i => v i j) : OmegaPower M), fun d => (hφ _ _).mp ?_⟩
  have h := (omega_los (φ d) r (fun j i => v i j)).mpr (hv d)
  rw [hr] at h
  exact h

theorem power_model (T : L.Theory) [Nonempty M] [h : M ⊨ T] : OmegaPower M ⊨ T :=
  ((diagonalEmbedding L (M := M)).theory_model_iff T).mp h

theorem omega_holds [Nonempty M] (φ : L.Formula (α ⊕ β))
    (a : ℕ → α → M) (b : ℕ → β → M) :
    Holds (M := OmegaPower M) φ (fun j => ((fun i => a i j) : OmegaPower M))
      (fun j => ((fun i => b i j) : OmegaPower M)) ↔
      ∀ᶠ i in (hyperfilter ℕ).toFilter, Holds φ (a i) (b i) :=
  omega_los φ (fun j i => a i j) (fun j i => b i j)

theorem transfer_chain [Nonempty M] {φ : L.Formula (α ⊕ α)} {n : ℕ}
    (h : OrderedWithoutCycle (Holds (M := M) φ) n) :
    OrderedWithoutCycle (Holds (M := OmegaPower M) φ) n := by
  obtain ⟨⟨a,ha⟩,hc⟩ := h
  refine ⟨⟨fun i => diagonalEmbedding L ∘ a i, ?_⟩, ?_⟩
  · intro i j hij
    have e := (diagonalEmbedding L).map_formula φ (Sum.elim (a i) (a j))
    rw [show (diagonalEmbedding L) ∘ Sum.elim (a i) (a j) =
      Sum.elim (diagonalEmbedding L ∘ a i) (diagonalEmbedding L ∘ a j) from
        funext fun k => by cases k <;> rfl] at e
    exact e.mpr (ha _ _ hij)
  · rintro ⟨z,hz,hedge⟩
    choose v hv using fun i => omega_reps (z i)
    let w (i : ℕ) := if i = n then v 0 else v i
    have hw (i : ℕ) : (fun k => (w i k : OmegaPower M)) = z i := by
      by_cases hi : i = n
      · subst i
        simpa [w] using (hv 0).trans hz.symm
      · simpa [w,hi] using hv i
    have hall : ∀ᶠ k in (hyperfilter ℕ).toFilter, ∀ i : Fin n,
        Holds φ (fun j => w i.val j k) (fun j => w (i.val+1) j k) := by
      apply eventually_all.mpr
      intro i
      apply (omega_los φ (w i.val) (w (i.val+1))).mp
      rw [hw,hw]
      exact hedge _ i.isLt
    obtain ⟨k,hk⟩ := hall.exists
    have ww : w n = w 0 := by simp [w]
    exact hc ⟨fun i j => w i j k, congrArg (fun u : α → ℕ → M => fun j => u j k) ww, fun i hi => hk ⟨i,hi⟩⟩

end
end SimplicityViaCuts
