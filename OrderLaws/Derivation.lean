module
public import OrderLaws.Rules
public import OrderLaws.Locality

/-!
# Deriving the projection and amalgamation bounds from the intrinsic rules
-/
@[expose] public section
noncomputable section
namespace OrderLaws.Diagram
open Finset
open scoped Classical
variable (D : Diagram) {S : Set ℕ} {μ : Law World} {n : ℕ}
  {L : Finset Atom} {A : Set ℕ}

theorem partial_sound (hp : ∀ p : Atom, p.valid → p.rank = n → p.span ⊆ A ∩ S →
    D.yes p → μ.ev p.pay ≤ 2 * funds (n+1)) (ho : Admissible n S L) (ne : L.Nonempty)
    (pass : D.Pass n L A) :
    (D.costs S n μ).frame.Feasible L A (funds n - gap (funds n) L.card) := by
  let c := D.costs S n μ
  let s := level n
  apply c.sound s ho.cap
  intro w hw
  have hw' := (s.net ↥L).prob w hw
  have sub : A ∩ unionSpan L ⊆ unionSpan L := Set.inter_subset_right
  have hs := unionSpan_finite L
  obtain ⟨p,hp₀,hn,hsp,hb⟩ := approximate (hs.subset sub) (ho.npos ne)
    ((Set.ncard_le_ncard sub hs).trans ho.2) (c.ordinary_order_test rfl s L A w)
    (c.test_bound s hw')
  have yes := pass p hp₀ hn hsp (D.cert_of_test ho hw' (fun o => (hb o).1))
  have h₁ := hp p hp₀ hn (fun _ hx => ⟨(hsp hx).1, ho.sub (hsp hx).2⟩) yes
  have h₂ : μ.ev (c.test s L A w) ≤ μ.ev (p.pay + fun _ => funds (n+1)) :=
    μ.mono (fun o => (hb o).2)
  rw [map_add, μ.const] at h₂
  change μ.ev (c.test s L A w) ≤ 4 * funds (n+1)
  linarith [funds_pos (n+1)]

/-- Only the tests born at this level and the old atoms that are
large at this level need numerical bounds. -/
structure Funded (S : Set ℕ) (μ : Law World) (n : ℕ) : Prop where
  old : ∀ a ∈ pool S n, D.Large μ n a →
    μ.ev (D.delta a n) ≤ D.credit a n + 2 * funds (n+1)
  fresh : ∀ a : Atom, a.valid → a.rank = n → a.span ⊆ S →
    μ.ev (D.cost a) ≤ 2 * funds (n+1)

theorem funded (hp : D.Paid S μ) (n : ℕ) : D.Funded S μ n :=
  ⟨fun _ ha _ => D.excess hp ha.1 ha.2.2 n,fun _ ha hr hs =>
    hr ▸ D.label_bound hp ha hs⟩

theorem sound (hp : D.Funded S μ n) (ho : Admissible n S L) (ne : L.Nonempty)
    (pass : D.Pass n L A) :
    (D.costs S n μ).frame.Feasible L A (funds n - gap (funds n) L.card) := by
  apply D.partial_sound _ ho ne pass
  intro p hv hr hs yes
  have h := hp.fresh p hv hr (hs.trans Set.inter_subset_right)
  rwa [D.cost_of_yes yes] at h

theorem forced (hp : D.Funded S μ n) (ho : Admissible n S L)
    (f : (D.costs S n μ).frame.Feasible L A (funds n - 3 * gap (funds n) L.card)) :
    D.Pass n L A := by
  obtain ⟨ν,hν,hv⟩ := f
  intro p valid rank hs cert
  by_contra no
  have hl := hp.fresh p valid rank (hs.trans (Set.inter_subset_right.trans ho.sub))
  rw [D.cost_of_no no, μ.ev_neg] at hl
  have eq : ν.ev p.pay = μ.ev p.pay := Obs.same_mono (hs.trans Set.inter_subset_left) hν _ p.local_pay
  obtain ⟨i,hi,h⟩ := cert ν
  rw [eq] at h
  have hx : ν.ev ((D.costs S n μ).d i) ≤ funds n - 3 * gap (funds n) L.card := hv i hi
  rw [D.costs_in (ho.1 _ hi)] at hx
  have ht : 4 * funds (n+1) ≤ gap (funds n) L.card / 100 := (level n).tail_bound ho.cap
  linarith [funds_pos (n+1)]

def FreeAt (n : ℕ) (A S : Set ℕ) :=
  ∀ x ∈ A, ∀ y ∈ S, D.names n x y → y ∈ A

def layer (hp : D.Funded S μ n) : Layer ℕ Atom (Law World) where
  toFrame := (D.costs S n μ).frame
  s := level n
  names := fun x y => D.names n x y ∧ y ∈ S
  ok := Admissible n S
  hered := fun sub h => h.mono sub
  cap := fun h => h.cap
  bound := by
    intro i
    change μ.ev ((D.costs S n μ).d i) ≤ funds n + 4 * funds (n+1)
    by_cases h : i ∈ pool S n
    · rw [D.costs_in h]
      by_cases hl : D.Large μ n i
      · linarith [hp.old i h hl,D.credit_le i n,funds_pos (n+1)]
      · unfold Large at hl
        linarith [funds_pos n,funds_pos (n+1)]
    · rw [D.costs_out h,map_zero]
      linarith [funds_pos n, funds_pos (n+1)]
  owner := by
    intro i h
    change funds n/2 < μ.ev ((D.costs S n μ).d i) at h
    by_cases hi : i ∈ pool S n
    · rw [D.costs_in hi] at h
      have hc : D.covers n i := by
        by_contra hn
        have he := hp.old i hi h
        simp only [credit,hn,and_false,ite_false] at he
        linarith [funds_pos n, funds_next n]
      obtain ⟨x,hx,hy⟩ := hc
      exact ⟨x,hx,fun y h' hne => ⟨hy y h' hne,hi.2.2 h'⟩⟩
    · rw [D.costs_out hi,map_zero] at h
      linarith [funds_pos n]
  pass := D.Pass n
  sound := fun h ne _ p => D.sound hp h ne p
  forced := fun h _ _ f => D.forced hp h f

theorem layer_active (hp : D.Funded S μ n) (ho : Admissible n S L) :
    (D.layer hp).Permit (D.layer hp).names L A ↔ D.Active n L A := by
  constructor
  · intro h
    exact ⟨h.1, fun x hx ha y hy hn => h.2 x hx ha y hy ⟨hn,ho.sub hy⟩⟩
  · intro h
    exact ⟨h.1, fun x hx ha y hy hn => h.2 x hx ha y hy hn.1⟩

theorem layer_large (hp : D.Funded S μ n) {a : Atom} (hl : (D.layer hp).Large a) :
    a ∈ pool S n ∧ D.Large μ n a := by
  change funds n/2 < μ.ev ((D.costs S n μ).d a) at hl
  by_cases ha : a ∈ pool S n
  · rw [D.costs_in ha] at hl
    exact ⟨ha,hl⟩
  · rw [D.costs_out ha,map_zero] at hl
    linarith [funds_pos n]

theorem rule_of_layer (hp : D.Funded S μ n) (h : (D.layer hp).Legal) : D.Rule S n :=
  fun L A ho ne ha => h L A ho ne ((D.layer_active hp ho).mpr ha)

/-- Check only those lists every member of which is large. -/
theorem check_step (hp : D.Funded S μ n)
    (h : ∀ L A, Admissible n S L → L.Nonempty → D.Active n L A →
        (∀ a ∈ L, D.Large μ n a) → D.Pass n L A) : D.Rule S n :=
  D.rule_of_layer hp ((D.layer hp).of_large fun L A ho ne act big =>
    h L A ho ne ((D.layer_active hp ho).mp act)
      (fun a ha => (D.layer_large hp (big a ha)).2))

theorem combine_step (hp : D.Funded S μ n) {B C : Set ℕ} (hb : D.Rule B n)
    (hc : D.Rule C n) (hf : D.FreeAt n B S)
    (nomix : ∀ a ∈ pool S n, D.Large μ n a → a.span ⊆ B ∨ a.span ⊆ C) :
    D.Rule S n := by
  apply D.rule_of_layer hp
  apply (D.layer hp).amalgam (B := B) (C := C)
  · intro L A ho ne act sub
    exact hb L A (Admissible.change ho sub) ne ((D.layer_active hp ho).mp act)
  · intro L A ho ne act sub
    exact hc L A (Admissible.change ho sub) ne ((D.layer_active hp ho).mp act)
  · exact fun x hx y hy => hf x hx y hy.2 hy.1
  · intro a hl
    obtain ⟨ha,h⟩ := D.layer_large hp hl
    exact nomix a ha h

theorem check (hp : D.Paid S μ)
    (h : ∀ L A, Admissible n S L → L.Nonempty → D.Active n L A →
        (∀ a ∈ L, D.Large μ n a) → D.Pass n L A) : D.Rule S n :=
  D.check_step (D.funded hp n) h

theorem combine (hp : D.Paid S μ) {B C : Set ℕ} (hb : D.Rule B n)
    (hc : D.Rule C n) (hf : D.FreeAt n B S)
    (nomix : ∀ a ∈ pool S n, D.Large μ n a → a.span ⊆ B ∨ a.span ⊆ C) :
    D.Rule S n := D.combine_step (D.funded hp n) hb hc hf nomix

end OrderLaws.Diagram
end
end
