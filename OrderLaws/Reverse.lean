module
public import OrderLaws.Pairs

/-! # From two pairs on opposite sides of a cut to a reversed inclusion -/
@[expose] public section
noncomputable section
namespace OrderLaws
open Diagram

variable {I α β : Type} {D : Diagram} {μ : Law World} {k n : ℕ}
  {φ : LStar.Formula (α ⊕ β)} {x : α → ℕ} {y : I → β → ℕ}

theorem reverse_row [Finite I] [Finite α] [Finite β] (h : Detects φ k)
    (hd : D.Rich) (hk : k ≤ n) (r : RowData D n (D.list k x) (D.lists k y))
    (ld : D.Legal (scope (D.list k x) (D.lists k y)) μ)
    {f g : Bool → I} (hf : Function.Injective f)
    (eq : profile D n (double (expand D n (D.lists k y)) f) =
      profile D n (double (expand D n (D.lists k y)) g))
    (no : ¬D.instanceOf φ x (y (f false))) (yes : D.instanceOf φ x (y (g false)))
    (cl : Close μ n (funds n/4) (pairList D k x (y (f false))) (pairList D k x (y (f true))))
    (cl' : Close μ n (funds n/4) (pairList D k x (y (g false))) (pairList D k x (y (g true)))) :
    ∃ z, D.instanceOf φ z (y (f false)) ∧ ¬D.instanceOf φ z (y (f true)) := by
  let X := D.list k x
  let Y := D.lists k y
  let T := scope X (Y ∘ f)
  obtain ⟨B,C,l⟩ := r.layout
  obtain ⟨p,m⟩ := r.pairMove eq
  have e : (B ∩ T) ∪ (C ∩ T) = T := (l.subrow hf).cover
  have lt : D.Legal ((B ∩ T) ∪ (C ∩ T)) μ := by
    rw [e]
    exact ld.restrict (scope_mono X Y f)
  have lp : (D.pull p).Legal ((B ∩ T) ∪ (C ∩ T)) (μ.pull p) := by
    rw [e]
    apply Legal.pull
    apply ld.restrict
    rw [← l.cover]
    rintro _ ⟨a,ha,rfl⟩
    exact m.within l ha
  have fix : Carries p X X := (m.moves false).fixes.carries Set.Subset.rfl
  have my (i) : Carries p (Y (f i)) (Y (g i)) := (m.moves i).params
  have ly : (D.pull p).instanceOf φ x (y (f false)) := by
    rw [holds_pull,fix.base.comp,(my false).base.comp]
    exact yes
  have close : Close (μ.pull p) n (funds n/4) (pairList D k x (y (f false)))
      (pairList D k x (y (f true))) :=
    cl'.go (fix.sum (my false)) (fix.sum (my true))
  apply reverse_pair (y := y ∘ f) h hd (hd.pull p) hk (r.select hf) (l.subrow hf) lt lp
    _ _ (fun _ hi => m.agreeB l hi) _ fix.list_eq (my false).list_eq no ly cl close
  · rw [e]
    exact fun _ hi => m.free l (fun _ hz => m.b_iff l hz) l.left hi
  · rw [e]
    exact fun _ hi => m.free l (fun z _ => m.c_iff l z) l.right hi
  · exact fun i _ => ((D.alike_fixed ((m.moves false).fixed_C l) i).weak).restrict
      Set.inter_subset_left

end OrderLaws
end
end
