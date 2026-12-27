module
public import OrderLaws.Chains

/-! # A bound on increasing chains of instances of each formula -/
@[expose] public section
noncomputable section
namespace OrderLaws
open Diagram
open scoped Classical

variable {α β : Type} [Finite α] [Finite β] {D : Diagram}
  {φ : LStar.Formula (α ⊕ β)} {k n m : ℕ}

private theorem no_homogeneous_chain (hd : D.Rich) (h : Detects φ k)
    (hk : k ≤ n) (hn : 0 < n)
    (bound : Nat.card (Slots α k) + Nat.card Four * Nat.card (Slots β k) ≤ n)
    (hm : 2 ≤ m) {L : Type} [Finite L] (size : Nat.card L + watchSize (Slots α k) n < m)
    (bin : Law World → ((Slots α k ⊕ Slots β k) → ℕ) → L)
    (close : ∀ μ u v, bin μ u = bin μ v → Close μ n (funds n/4) u v)
    {y : Fin (m+m) → β → ℕ}
    (hom : Pairs D n (expand D n (D.lists k y))) :
    ¬Increasing (D.instanceOf φ) y := by
  intro chain
  obtain ⟨x,no,yes⟩ := chain.cut (by omega)
  let X := D.list k x
  let Y := D.lists k y
  let U := expand D n Y
  obtain ⟨μ,legal⟩ := hd.1 _ (scope_finite X Y)
  let col (i) := bin μ (pairList D k x (y i))
  let a₀ : Fin (m+m) := ⟨0,by omega⟩
  let a₁ : Fin (m+m) := ⟨1,by omega⟩
  let a₂ : Fin (m+m) := ⟨2,by omega⟩
  have h₀₁ : a₀ < a₁ := Nat.zero_lt_succ _
  have h₁₂ : a₁ < a₂ := by change 1 < 2; decide
  have un := hom.uniform h₀₁ h₁₂
  have sep := hom.separate h₀₁ h₁₂
  obtain ⟨a,b,c,d,hab,bm,mc,hcd,eq,eq',av⟩ :=
    find_four (D := D) size X U sep col
  have hbc : b < c := Nat.lt_of_lt_of_le bm mc
  let s := quad a b c d
  have inj : Function.Injective s := quad_inj hab hbc hcd
  have r : RowData D n X (Y ∘ s) := ⟨hn,(scope_card _ _).trans bound,
    un.select s,sep.select inj,av⟩
  let f : Bool → Four := fun j => (false,j)
  let g : Bool → Four := fun j => (true,j)
  have hf : Function.Injective f := fun _ _ e => congrArg Prod.snd e
  have same : profile D n (double (expand D n (Y ∘ s)) f) =
      profile D n (double (expand D n (Y ∘ s)) g) := hom a b c d hab hcd
  obtain ⟨z,low,high⟩ := reverse_row (x := x) (y := y ∘ s) (f := f) (g := g)
    h hd hk r (legal.restrict (scope_mono X Y s)) hf same
    (no a ((Fin.lt_def.mp hab).trans bm)) (yes c mc)
    (close _ _ _ eq) (close _ _ _ eq')
  exact high ((chain a b hab).1 z low)

/-- No formula of the graph has arbitrarily long chains under strict
inclusion of sections. The bound works for all rich diagrams. -/
theorem no_chains (φ : LStar.Formula (α ⊕ β)) :
    ∃ N, ∀ (D : Diagram), D.Rich → ∀ y : Fin N → β → ℕ, ¬Increasing (D.instanceOf φ) y := by
  obtain ⟨k,h⟩ := detects φ
  let J := Slots α k
  let K := Slots β k
  let n := k + (Nat.card J + Nat.card Four * Nat.card K) + 1
  obtain ⟨L,fin,bin,close⟩ := bins (J ⊕ K) n (ε := funds n/4) (by linarith [funds_pos n])
  let m := Nat.card L + watchSize J n + 2
  obtain ⟨N,hN⟩ := Ramsey.pairs (Profile (More K n ⊕ More K n) n) (m+m)
  refine ⟨N,?_⟩
  intro D hd y chain
  let U := expand D n (D.lists k y)
  obtain ⟨s,v,hs,eq⟩ := hN (fun i j => profile D n (Sum.elim (U i) (U j)))
  have hom : Pairs D n (expand D n (D.lists k (y ∘ s))) :=
    fun i j a b ij ab => (eq i j ij).trans (eq a b ab).symm
  have b : Nat.card J + Nat.card Four * Nat.card K ≤ n := by unfold n; omega
  exact no_homogeneous_chain hd h (show k ≤ n by unfold n; omega)
    (by unfold n; omega) b (show 2 ≤ m by unfold m; omega)
    (show Nat.card L + watchSize J n < m by unfold m; omega)
    bin close hom (chain.select hs)

end OrderLaws
end
end
