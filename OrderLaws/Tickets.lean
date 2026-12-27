module
public import OrderLaws.Piece

/-! # Countably many extension requirements -/
@[expose] public section
noncomputable section
namespace OrderLaws
open scoped Classical
open Diagram

def Record (C : Finset ℕ) (n : ℕ) :=
  ((Σ i : Fin (n+1), Fin i.val) → ↥C → ↥C → Prop) × (↥(pool C (n+1)) → Prop)

instance (C n) : Finite (Record C n) := by
  have := (finite_pool C.finite_toSet (n+1)).to_subtype
  unfold Record
  infer_instance

def record (D : Diagram) (C : Finset ℕ) (n : ℕ) : Record C n :=
  ⟨fun i x y => D.f _ i.2 x = y.val,fun a => D.yes a⟩

theorem record_trace {D E : Diagram} {C : Finset ℕ} {n : ℕ}
    (h : record D C n = record E C n) {i} (hi : i ≤ n) :
    D.Trace E C i := by
  constructor
  · intro a hv hr hs
    have ha : a ∈ pool C (n+1) := ⟨hv,hr.symm ▸ Nat.lt_succ_of_le hi,hs⟩
    exact Iff.of_eq (congrArg (fun r : Record C n => r.2 ⟨a,ha⟩) h)
  · intro j x hx hy
    have eq := congrArg (fun r : Record C n => r.1 ⟨⟨i, Nat.lt_succ_of_le hi⟩,j⟩
      ⟨x,hx⟩ ⟨D.f i j x,hy⟩) h
    exact Eq.mp eq rfl

abbrev Ticket := Σ C : Finset ℕ, Finset ℕ × (Σ n : ℕ, Record C n)

def ticket (C A : Finset ℕ) (n : ℕ) (D : Diagram) : Ticket :=
  ⟨C,A,n,record D C n⟩

theorem all_tickets : ∃ f : ℕ → Ticket, Function.Surjective f := by
  have : Nonempty Ticket := ⟨ticket ∅ ∅ 0 Piece.start.D⟩
  exact exists_surjective_nat Ticket

namespace Piece

def Responds (U : Piece) (t : Ticket) : Prop :=
  let C := t.1
  let A := t.2.1
  let n := t.2.2.1
  ↑A ⊆ U.S ∧
  ∀ Q : Diagram, Q.Request C A n → record Q C n = t.2.2.2 →
    (∀ i ≤ n, Q.Alike U.D A i) →
    ∃ p : Perm, Fixes p A ∧ p '' (C : Set ℕ) ⊆ U.S ∧
      ∀ i < n, Q.Trace (U.D.pull p) C i

theorem respond (U : Piece) (t : Ticket) (x : ℕ) :
    ∃ V : Piece, U.Next V ∧ x ∈ V.S ∧ V.Responds t := by
  rcases t with ⟨C,A,n,r⟩
  obtain ⟨W,nw,inc⟩ := U.enlarge (A.finite_toSet.insert x)
  have ha : (A : Set ℕ) ⊆ W.S := (Set.subset_insert _ _).trans inc
  have hx : x ∈ W.S := inc (Set.mem_insert x _)
  by_cases possible : ∃ Q : Diagram, Q.Request C A n ∧ record Q C n = r ∧
      (∀ i ≤ n, Q.Alike W.D A i)
  · obtain ⟨Q,req,eq,agree⟩ := possible
    obtain ⟨V,nv,p,hp,sub,copy⟩ := W.realize req ha agree
    refine ⟨V,nw.trans nv,nv.1 hx,ha.trans nv.1,?_⟩
    intro Q' _ eq' _
    refine ⟨p,hp,sub,?_⟩
    intro i hi
    exact (record_trace (eq'.trans eq.symm) hi.le).trans (copy i hi)
  · exact ⟨W,nw,hx,ha,fun Q req eq agree => (possible ⟨Q,req,eq,agree⟩).elim⟩

theorem stages (U₀ : Piece) : ∃ f : ℕ → Piece, f 0 = U₀ ∧ (∀ i j, i ≤ j → (f i).Next (f j)) ∧
    (∀ i, i ∈ (f (i+1)).S) ∧ ∀ t, ∃ i, (f i).Responds t := by
  obtain ⟨g,hg⟩ := all_tickets
  choose step hs using respond
  let f : ℕ → Piece := Nat.rec U₀ (fun i U => step U (g i) i)
  refine ⟨f,rfl,?_,fun i => (hs (f i) (g i) i).2.1,?_⟩
  · intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact Next.refl _
    | succ j _ ih => exact ih.trans (hs (f j) (g j) j).1
  · intro t
    obtain ⟨i,rfl⟩ := hg t
    exact ⟨i+1,(hs (f i) (g i) i).2.2⟩

end Piece
end OrderLaws
end
end
