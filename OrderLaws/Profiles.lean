module
public import OrderLaws.Tuple
public import Mathlib.Basic.Finite.Sigma

/-!
# Finitely many local observations

The index type `TestOn I n` consists of the labels born before stage n
with an argument position in I for each slot. Tuples need not be injective.
-/
@[expose] public section
noncomputable section
namespace OrderLaws
open scoped Classical

abbrev TestOn (I : Type) (n : ℕ) := Σ t : ↥(prior n), Fin t.1.ar → I

variable {I J : Type} {n k : ℕ} {u v : I → ℕ} {p : Perm}

def TestOn.atTuple (t : TestOn I n) (u : I → ℕ) : Atom :=
  ⟨t.1,u ∘ t.2⟩

theorem TestOn.mem (t : TestOn I n) (u : I → ℕ) :
    t.atTuple u ∈ pool (Set.range u) n := by
  have h := (prior_iff _ _).mp t.1.2
  exact ⟨h.1,h.2,by rintro _ ⟨j,rfl⟩; exact ⟨_,rfl⟩⟩

theorem represents {a : Atom} (h : a ∈ pool (Set.range u) n) :
    ∃ t : TestOn I n, t.atTuple u = a := by
  have hs (j) := h.2.2 (a.val_mem j)
  choose f hf using hs
  refine ⟨⟨⟨a.tag,(prior_iff a.tag n).mpr ⟨h.1,h.2.1⟩⟩,f⟩,?_⟩
  change Atom.mk a.tag (u ∘ f) = _
  rw [show u ∘ f = a.arg from funext hf]

theorem TestOn.go (t : TestOn I n) (h : Carries p u v) :
    (t.atTuple u).go p = t.atTuple v := by
  unfold Atom.go atTuple
  congr 1
  exact funext fun j => h (t.2 j)

abbrev Profile (I : Type) (n : ℕ) :=
  (I → I → Prop) × (TestOn I (n+1) → Prop) ×
    ((Σ i : Fin (n+1), Fin i.val) → I → I → Prop)

def profile (D : Diagram) (n : ℕ) (u : I → ℕ) : Profile I n :=
  ⟨Eqs u,fun t => D.yes (t.atTuple u),fun i a b => D.f _ i.2 (u a) = u b⟩

variable {D E : Diagram}

theorem profile_eqs (h : profile D n u = profile E n v) : Eqs u = Eqs v :=
  congrArg Prod.fst h

theorem profile_f (h : profile D n u = profile E n v) {i} (hi : i ≤ n)
    (j : Fin i) (a b) : D.f i j (u a) = u b ↔ E.f i j (v a) = v b :=
  Iff.of_eq (congrArg (fun r : Profile I n => r.2.2 ⟨⟨i,Nat.lt_succ_of_le hi⟩,j⟩ a b) h)

theorem profile_yes (h : profile D n u = profile E n v)
    (t : TestOn I (n+1)) : D.yes (t.atTuple u) ↔ E.yes (t.atTuple v) :=
  Iff.of_eq (congrArg (fun r : Profile I n => r.2.1 t) h)

theorem profile_match (h : profile D n u = profile E n v) (hp : Carries p u v)
    {i} (hi : i ≤ n) : D.Match (E.pull p) (Set.range u) i := by
  constructor
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    rw [Diagram.pull_names,hp a,hp b]
    have eq := Eqs.same (profile_eqs h) a b
    simp only [Diagram.names,ne_eq,eq,profile_f h hi]
  · intro a ha hr hs
    obtain ⟨t,rfl⟩ := represents (u := u) (a := a) (n := n+1)
      ⟨ha,hr.symm ▸ Nat.lt_succ_of_le hi,hs⟩
    change _ ↔ E.yes ((t.atTuple u).go p)
    rw [t.go hp]
    exact profile_yes h t

theorem profile_reindex (h : profile D n u = profile E n v) (f : J → I) :
    profile D n (u ∘ f) = profile E n (v ∘ f) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact funext fun a => funext fun b => propext (Eqs.same (profile_eqs h) (f a) (f b))
  · exact funext fun t => propext (profile_yes h ⟨t.1,f ∘ t.2⟩)
  · exact funext fun i => funext fun a => funext fun b =>
      propext (profile_f h (Nat.le_of_lt_succ i.1.2) i.2 (f a) (f b))

end OrderLaws
end
end
