module
public import Effective.Enumeration

/-!
# Coding the relations and their instances

The external language uses integer indices. The interpretation sends the
index j in Fin (mesh n) to the comparison with (j+1) / mesh n.
-/
@[expose] public section
namespace OrderLaws.Effective

inductive Rel where
  | edge
  | compare (n : ℕ) (j : Fin (mesh (n+1)))
deriving DecidableEq

def Rel.level : Rel → ℕ
  | .edge => 0
  | .compare n _ => n+1

def Rel.arity : Rel → ℕ
  | .edge => 2
  | .compare n _ => n+1

noncomputable def Rel.tag : Rel → Tag
  | .edge => OrderLaws.edge
  | .compare n j => predicate (n+1) j

@[simp] theorem Rel.level_tag (r : Rel) : r.tag.level = r.level := by cases r <;> rfl
@[simp] theorem Rel.arity_tag (r : Rel) : r.tag.ar = r.arity := by cases r <;> rfl

theorem Rel.valid (r : Rel) : r.tag.valid := by
  cases r with
  | edge => exact edge_valid
  | compare n j => exact predicate_valid (Nat.succ_pos n) j

theorem Rel.onto {t : Tag} (h : t.valid) : ∃ r : Rel, r.tag = t := by
  classical
  change t ∈ fresh t.level at h
  generalize t.level = n at h
  cases n with
  | zero => exact ⟨.edge, (show t = OrderLaws.edge by simpa [fresh] using h).symm⟩
  | succ i =>
    rw [fresh,ite_eq_right (Nat.succ_ne_zero _)] at h
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp h
    exact ⟨.compare i j,e⟩

theorem Rel.injective : Function.Injective Rel.tag := by
  intro r s e
  have h := congrArg Tag.level e
  rw [level_tag,level_tag] at h
  cases r <;> cases s <;> simp only [level,Nat.succ.injEq,reduceCtorEq] at h
  · rfl
  · rename_i n i m j
    subst m
    have eq : threshold i = threshold j := congrArg Tag.t e
    have pos : (mesh (n+1) : ℝ) ≠ 0 := by exact_mod_cast (mesh_pos _).ne'
    have := add_right_cancel ((div_left_inj₀ pos).mp eq)
    have same : i.val = j.val := by exact_mod_cast this
    rw [Fin.ext same]

def symbolsAt : ℕ → List Rel
  | 0 => [.edge]
  | n+1 => (List.finRange (mesh (n+1))).map (Rel.compare n)

theorem mem_symbolsAt {r : Rel} {n : ℕ} :
    r ∈ symbolsAt n ↔ r.level = n := by
  constructor
  · intro h
    cases n with
    | zero =>
      have e : r = .edge := List.mem_singleton.mp h
      rw [e]; rfl
    | succ m =>
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      rfl
  · rintro rfl
    cases r with
    | edge => exact List.mem_singleton.mpr rfl
    | compare n j => exact List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩

abbrev Fact (α : Type) := Σ r : Rel, Fin r.arity → α

def Fact.map {α β : Type} (a : Fact α) (f : α → β) : Fact β := ⟨a.1,f ∘ a.2⟩

def Fact.args {α : Type} (a : Fact α) := List.ofFn a.2

noncomputable def Fact.atom (a : Fact ℕ) : Atom :=
  ⟨a.1.tag,fun i => a.2 (Fin.cast a.1.arity_tag i)⟩

@[simp] theorem Fact.valid (a : Fact ℕ) : a.atom.valid := a.1.valid

@[simp] theorem Fact.rank (a : Fact ℕ) : a.atom.rank = a.1.level := a.1.level_tag

theorem Fact.atom_inj : Function.Injective Fact.atom := by
  rintro ⟨r,x⟩ ⟨s,y⟩ e
  have t : r = s := Rel.injective (congrArg Atom.tag e)
  subst s
  have v : (fun i => x (Fin.cast r.arity_tag i)) = fun i => y (Fin.cast r.arity_tag i) :=
    eq_of_heq (Atom.mk.inj e).2
  have u : x = y := by
    ext i
    simpa using congrFun v (Fin.cast r.arity_tag.symm i)
  rw [u]

theorem Fact.onto {a : Atom} (h : a.valid) : ∃ b : Fact ℕ, b.atom = a := by
  obtain ⟨t,x⟩ := a
  obtain ⟨r,rfl⟩ := Rel.onto h
  refine ⟨⟨r,fun i => x (Fin.cast r.arity_tag.symm i)⟩,?_⟩
  simp [atom]

theorem Fact.span (a : Fact ℕ) : a.atom.span = Set.range a.2 := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨Fin.cast a.1.arity_tag i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨Fin.cast a.1.arity_tag.symm i,by simp [atom]⟩

@[simp] theorem Fact.mem_args (a : Fact ℕ) (x : ℕ) : x ∈ a.args ↔ x ∈ a.atom.span := by
  rw [args,List.mem_ofFn,span]
  rfl

def instances (l : List ℕ) (n : ℕ) : List (Fact ℕ) :=
  (symbolsAt n).flatMap fun r => (vectors l r.arity).map (Sigma.mk r)

theorem mem_instances {l : List ℕ} {n : ℕ} {a : Fact ℕ} :
    a ∈ instances l n ↔ a.atom.rank = n ∧ a.atom.span ⊆ elements l := by
  rw [Fact.rank,Fact.span,instances,List.mem_flatMap]
  constructor
  · rintro ⟨r,hr,h⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    refine ⟨mem_symbolsAt.mp hr,?_⟩
    rintro _ ⟨i,rfl⟩
    exact mem_vectors.mp hx i
  · rintro ⟨hr,h⟩
    exact ⟨a.1,mem_symbolsAt.mpr hr,List.mem_map.mpr ⟨a.2,
      mem_vectors.mpr (fun i => h ⟨i,rfl⟩),rfl⟩⟩

def below (l : List ℕ) (n : ℕ) := (List.range n).flatMap (instances l)

theorem mem_below {l : List ℕ} {n : ℕ} {a : Fact ℕ} :
    a ∈ below l n ↔ a.atom.rank < n ∧ a.atom.span ⊆ elements l := by
  simp [below,List.mem_flatMap,mem_instances]

end OrderLaws.Effective
end
