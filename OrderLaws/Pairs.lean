module
public import OrderLaws.Switch

/-! # Aligning two ordered pairs of parameters over the witness -/
@[expose] public section
noncomputable section
namespace OrderLaws
open Diagram

variable {I J K : Type} {n : ℕ} {D : Diagram} {X : J → ℕ} {Y : I → K → ℕ}
  {B C : Set ℕ} {p : Perm} {f g : Bool → I}

def pair (a b : I) (i : Bool) := if i then b else a

theorem pair_injective {a b : I} (h : a ≠ b) : Function.Injective (pair a b) := by
  intro i j e
  cases i <;> cases j <;> simp_all [pair,Ne.symm h]

def double (Y : I → K → ℕ) (f : Bool → I) :=
  Sum.elim (Y (f false)) (Y (f true))

structure PairMove (D : Diagram) (n : ℕ) (X : J → ℕ) (Y : I → K → ℕ)
    (f g : Bool → I) (p : Perm) : Prop where
  moves : ∀ i, Move D n X Y (f i) (g i) p
  aligned : profile D n (double (expand D n Y) f) = profile D n (double (expand D n Y) g)

theorem RowData.pairMove [Finite J] [Finite K] (r : RowData D n X Y)
    (he : profile D n (double (expand D n Y) f) = profile D n (double (expand D n Y) g)) :
    ∃ p, PairMove D n X Y f g p := by
  let U := expand D n Y
  have eq (i j a) (h : U i a ∈ Set.range X ∨ U j a ∈ Set.range X) : U i a = U j a := by
    rcases h with hi|hj
    · exact (r.uniform.constant (i := i) (a := a) (r.avoid _ ⟨i,a,rfl⟩
        (watch_sub _ _ _ hi)) j).symm
    · exact r.uniform.constant (i := j) (a := a) (r.avoid _ ⟨j,a,rfl⟩
        (watch_sub _ _ _ hj)) i
  obtain ⟨p,hp,hx⟩ := align_fix (profile_eqs he) X (by
    rintro (a|a)
    · exact eq _ _ a
    · exact eq _ _ a)
  refine ⟨p,?_,he⟩
  rintro (_|_)
  · exact ⟨Carries.left hp,hx⟩
  · exact ⟨Carries.right hp,hx⟩

namespace PairMove
variable (m : PairMove D n X Y f g p)
include m

theorem double_map : Carries p (double (expand D n Y) f) (double (expand D n Y) g) :=
  (m.moves false).maps.sum (m.moves true).maps

theorem within (l : Layout D n X Y B C) {z : ℕ} (hz : z ∈ scope X (Y ∘ f)) :
    p z ∈ B ∪ C := by
  rcases hz with hx|⟨i,hy⟩
  · exact Or.inr (l.wit (((m.moves false).fixes z hx).symm ▸ hx))
  · exact Or.inl (l.params (entries_sub _ _ ((m.moves i).params.mem hy)))

theorem b_iff (l : Layout D n X Y B C) {z : ℕ} (hz : z ∈ scope X (Y ∘ f)) :
    p z ∈ B ↔ z ∈ B := by
  rcases hz with hx|⟨i,hy⟩
  · rw [(m.moves false).fixes z hx]
  · exact iff_of_true (l.params (entries_sub _ _ ((m.moves i).params.mem hy)))
      (l.params (entries_sub Y (f i) hy))

theorem c_iff (l : Layout D n X Y B C) (z : ℕ) : p z ∈ C ↔ z ∈ C := by
  have h := (m.moves false).fixed_C l
  exact ⟨fun hz => p.injective (h _ hz) ▸ hz,fun hz => (h _ hz).symm ▸ hz⟩

theorem free (l : Layout D n X Y B C) {A : Set ℕ}
    (keep : ∀ z ∈ scope X (Y ∘ f), p z ∈ A ↔ z ∈ A)
    (cl : ∀ i ≤ n, D.FreeAt i A (B ∪ C)) {i} (hi : i ≤ n) :
    (D.pull p).FreeAt i (A ∩ scope X (Y ∘ f)) (scope X (Y ∘ f)) := by
  intro x hx y hy hn
  rw [pull_names] at hn
  exact ⟨(keep _ hy).mp (cl _ hi _ ((keep _ hx.2).mpr hx.1) _ (m.within l hy) hn),hy⟩

theorem agreeB (l : Layout D n X Y B C) {i} (hi : i ≤ n) :
    D.Match (D.pull p) (B ∩ scope X (Y ∘ f)) i := by
  apply (profile_match m.aligned m.double_map hi).restrict
  rw [double,range_sum]
  rintro z ⟨hb,hz⟩
  rcases hz with hx|⟨j,hy⟩
  · exact Or.inl (root_sub _ _ (l.bx ⟨hb,hx⟩))
  · cases j
    · exact Or.inl (expand_single _ _ _ _ hy)
    · exact Or.inr (expand_single _ _ _ _ hy)

end PairMove

theorem Carries.list_eq {x y : J → ℕ} (h : Carries p (D.list n x) (D.list n y)) :
    D.list n x = (D.pull p).list n x := by
  funext a
  apply p.injective
  rw [h a]
  change D.eval (y a.1) a.2.val = p ((D.pull p).eval (x a.1) a.2.val)
  rw [pull_eval,h.base a.1]

end OrderLaws
end
end
