module
public import Effective.Codes
public import OrderLaws.Expansion

/-!
# The language with numerical indices

Each relation symbol is given by its integer indices and the proof of
the indicated arity. Decoding is a language isomorphism. The inclusion
of the graph language into this presentation is computable.
-/
@[expose] public section
namespace OrderLaws.Effective
open FirstOrder FirstOrder.Language

def Indexed : Language := ⟨Unary,fun n => {r : Rel // r.arity = n}⟩

def graph : G →ᴸ Indexed where
  onFunction {_} f := nomatch (show Empty from f)
  onRelation {_} a := match (show Symbol _ from a) with
    | .arrow => ⟨.edge,rfl⟩

noncomputable section

def symbol (r : Rel) : Predicate r.arity :=
  match r with
  | .edge => Predicate.tag edge edge_valid
  | .compare n j => Predicate.tag (predicate (n+1) j) (predicate_valid (Nat.succ_pos _) _)

def decode : Indexed →ᴸ LStar where
  onFunction {_} f := f
  onRelation {_} a := a.property ▸ symbol a.val

def label {k} (a : LStar.Relations k) : Tag :=
  match (show Predicate _ from a) with | .tag t _ => t

theorem label_decode {k} (a : Indexed.Relations k) :
    label (decode.onRelation a) = a.val.tag := by
  change {r : Rel // r.arity = k} at a
  obtain ⟨r,rfl⟩ := a
  cases r <;> rfl

theorem decode_bijective (k) : Function.Bijective (@decode.onRelation k) := by
  constructor
  · intro a b eq
    have e := congrArg label eq
    rw [label_decode,label_decode] at e
    exact Subtype.ext (Rel.injective e)
  · intro a
    change Predicate k at a
    cases a with
    | tag t h =>
      obtain ⟨r,rfl⟩ := Rel.onto h
      cases r with
      | edge => exact ⟨⟨.edge,rfl⟩,rfl⟩
      | compare n j => exact ⟨⟨.compare n j,rfl⟩,rfl⟩

def encode : LStar →ᴸ Indexed where
  onFunction {_} f := f
  onRelation {k} a := (Equiv.ofBijective _ (decode_bijective k)).symm a

def languages : Indexed ≃ᴸ LStar where
  toLHom := decode
  invLHom := encode
  left_inv := by
    change LHom.mk _ _ = LHom.mk _ _
    congr 1
    funext n a
    exact (Equiv.ofBijective _ (decode_bijective n)).symm_apply_apply a
  right_inv := by
    change LHom.mk _ _ = LHom.mk _ _
    congr 1
    funext n a
    exact (Equiv.ofBijective _ (decode_bijective n)).apply_symm_apply a

theorem graph_commutes : decode.comp graph = includeGraph := by
  change LHom.mk _ _ = LHom.mk _ _
  congr 1
  funext n a
  change Symbol n at a
  cases a
  rfl

end
end OrderLaws.Effective
end
