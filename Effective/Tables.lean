module
public import Effective.Codes

/-!
# Finite diagrams on the first n natural numbers

The value n represents an undefined function value. A table is only
used through level n on the set {0,...,n-1}. Its arbitrary remaining
values have no bearing on the test.
-/
@[expose] public section
namespace OrderLaws.Effective

structure Table where
  fn : Op × ℕ → ℕ
  val : Fact ℕ → Bool

def tables (n : ℕ) : List Table :=
  let s := List.range n
  let F := maps ((ops n).product s) (List.range (n+1)) n
  let P := maps (below s (n+1)) [false,true] false
  F.flatMap fun f => P.map (Table.mk f)

noncomputable def Table.diagram (T : Table) : Diagram where
  f i j x := T.fn (⟨i,j⟩,x)
  yes a := ∃ b, b.atom = a ∧ T.val b = true

@[simp] theorem Table.yes (T : Table) (a : Fact ℕ) :
    T.diagram.yes a.atom ↔ T.val a = true := by
  constructor
  · rintro ⟨b,eq,h⟩
    rwa [← Fact.atom_inj eq]
  · exact fun h => ⟨a,rfl,h⟩

theorem tables_complete (D : Diagram) (n : ℕ) :
    ∃ T ∈ tables n, ∀ i ≤ n, D.Alike T.diagram (domain n) i := by
  classical
  let F (k : Op × ℕ) := min n (D.f k.1.1 k.1.2 k.2)
  let P (a : Fact ℕ) := decide (D.yes a.atom)
  obtain ⟨f,hf,eq⟩ := maps_complete ((ops n).product (List.range n)) (List.range (n+1)) n F
    (fun _ _ => List.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _)))
  obtain ⟨p,hp,ev⟩ := maps_complete (below (List.range n) (n+1)) [false,true] false P
    (by intro a _; cases P a <;> simp)
  let T : Table := ⟨f,p⟩
  refine ⟨T,List.mem_flatMap.mpr ⟨f,hf,List.mem_map.mpr ⟨p,hp,rfl⟩⟩,?_⟩
  intro i hi
  have signs : D.Signs T.diagram (domain n) i := by
    intro a hv hr hs
    obtain ⟨b,rfl⟩ := Fact.onto hv
    rw [Table.yes]
    change _ ↔ p b = true
    rw [ev b (mem_below.mpr ⟨Nat.lt_succ_of_le (hr.trans_le hi),hs⟩)]
    exact (decide_eq_true_eq).symm.to_iff
  have e (j : Fin i) (x) (hx : x ∈ domain n) :
      T.diagram.f i j x = min n (D.f i j x) :=
    eq (⟨i,j⟩,x) (List.mem_product.mpr ⟨mem_ops.mpr hi,hx⟩)
  refine ⟨⟨signs,?_⟩,⟨fun a hv hr hs => (signs a hv hr hs).symm,?_⟩⟩
  · intro j x hx hy
    rw [e j x hx,min_eq_right (mem_domain.mp hy).le]
  · intro j x hx hy
    rw [e j x hx,mem_domain] at hy
    rw [e j x hx,min_eq_right (by omega)]

end OrderLaws.Effective
end
