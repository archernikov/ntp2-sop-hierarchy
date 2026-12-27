module
public import Effective.Neighborhood

/-!
# Finding a copy of the base among bounded terms
-/
@[expose] public section
namespace OrderLaws.Effective

theorem maps_sound {ι β : Type} [DecidableEq ι] {keys : List ι} {vals : List β} {d : β}
    {g : ι → β} (h : g ∈ maps keys vals d) :
    ∀ x ∈ keys, g x ∈ vals := by
  induction keys generalizing g with
  | nil => simp
  | cons k l ih =>
    obtain ⟨f,hf,e⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp e
    intro x hx
    dsimp only
    split
    · exact hb
    next ne => exact ih hf x ((List.mem_cons.mp hx).resolve_left ne)

namespace Table

variable {r n : ℕ} {T U : Table} {u v : Fin r → ℕ} {l : List ℕ}

def matchBase (T U : Table) (n : ℕ) (l : List ℕ) (u v : Fin r → ℕ) : Bool :=
  (maps l (T.values (n+1) n u) 0).any fun g =>
    injectiveOn g l && ((List.finRange r).all fun i => g (v i) == u i) && U.fits T l g n

theorem matchBase_iff (ha : Set.range v ⊆ elements l) :
    T.matchBase U n l u v = true ↔
      ∃ p : Perm, p '' elements l ⊆ T.diagram.ball (n+1) n (Set.range u) ∧ p ∘ v = u ∧
        ∀ i ≤ n, U.diagram.Alike (T.diagram.pull p) (elements l) i := by
  simp only [matchBase,List.any_eq_true,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,
    true_implies,beq_iff_eq,injectiveOn_iff]
  rw [← T.values_eq]
  constructor
  · rintro ⟨g,hg,⟨hi,he⟩,hf⟩
    obtain ⟨p,e⟩ := extend_injection hi
    refine ⟨p,?_,?_,(fits_iff e n).mp hf⟩
    · rintro _ ⟨x,hx,rfl⟩
      rw [e x hx]
      exact maps_sound hg x hx
    · exact funext fun i => (e _ (ha ⟨i,rfl⟩)).trans (he i)
  · rintro ⟨p,hp,he,hf⟩
    obtain ⟨g,hg,e⟩ := maps_complete l (T.values (n+1) n u) 0 p
      (fun x hx => hp ⟨x,hx,rfl⟩)
    refine ⟨g,hg,⟨?_,?_⟩,(fits_iff (p := p) (fun x hx => (e x hx).symm) n).mpr hf⟩
    · intro x hx y hy eq
      apply p.injective
      rwa [← e x hx,← e y hy]
    · exact fun i => (e _ (ha ⟨i,rfl⟩)).trans (congrFun he i)

def permitted (T U : Table) (n : ℕ) (u v : Fin r → ℕ) : Bool :=
  (choices (List.range n)).any fun l =>
    ((List.finRange r).all fun i => decide (v i ∈ l)) &&
    (U.admissible n && U.closed n l) &&
    T.matchBase U n l u v

def Extension (T U : Table) (n : ℕ) (u v : Fin r → ℕ) :=
  ∃ (A : Set ℕ) (p : Perm), Set.range v ⊆ A ∧
    U.diagram.Request (domain n) A n ∧
    p '' A ⊆ T.diagram.ball (n+1) n (Set.range u) ∧ p ∘ v = u ∧
    ∀ i ≤ n, U.diagram.Alike (T.diagram.pull p) A i

theorem permitted_iff : T.permitted U n u v = true ↔ T.Extension U n u v := by
  have e (l : List ℕ) : ((List.finRange r).all fun i => decide (v i ∈ l)) = true ↔
      Set.range v ⊆ elements l := by
    simp only [List.all_eq_true,List.mem_finRange,decide_eq_true_eq,true_implies]
    exact ⟨fun h _ ⟨i,eq⟩ => eq ▸ (show v i ∈ elements l from h i),fun h i => h ⟨i,rfl⟩⟩
  simp only [permitted,List.any_eq_true,Bool.and_eq_true,e]
  constructor
  · rintro ⟨l,hl,⟨h,req⟩,hg⟩
    obtain ⟨p,hp⟩ := (matchBase_iff h).mp hg
    exact ⟨elements l,p,h,(U.request_iff (choices_subset hl)).mp (by simpa only [Bool.and_eq_true] using req),hp⟩
  · rintro ⟨A,p,h,req,hp⟩
    obtain ⟨l,hl,rfl⟩ := choices_complete req.inside
    exact ⟨l,hl,⟨h,by simpa only [Bool.and_eq_true] using (U.request_iff req.inside).mpr req⟩,
      (matchBase_iff h).mpr ⟨p,hp⟩⟩

end Table
end OrderLaws.Effective
end
