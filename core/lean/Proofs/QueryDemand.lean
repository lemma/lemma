module
public import Proofs.QueryDemandMust

/-! **G1 for the demand** (part B3a, `demand_finite`): in the world of the requests that widen a
request a plan accepts, and in the world of the requests that a plan may accept, for every place of
an answer and every choice of one root per class, the places whose records `query` asks for
(`DemRaw`), the canonical places whose records it computes (`DemCanon`), and the places whose
records `must` asks for (`MustDem`) are finitely many.

The proof is by the order `ν` (`step_props`) for the demand and by `μ` for `must`, each step from a
good place going to finitely many good places (`step_finite`, `mustNeeds_finite`). -/

@[expose] public section

namespace Lemma.Ir

open Classical

namespace Demand

open Ren QueryDepthW QueryDepthW.Rank

variable {w : World} {A : Annotations} {L : Limits} {ch : Key → Key}

/-! ## The closures -/

/-- A chain of steps from `a` is `a` itself or starts with a step from `a`. -/
theorem rtg_head {r : Place → Place → Prop} {a b : Place} (h : Relation.ReflTransGen r a b) :
    b = a ∨ ∃ c, r a c ∧ Relation.ReflTransGen r c b := by
  rcases Relation.ReflTransGen.cases_head h with rfl | ⟨c, h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨c, h1, h2⟩

/-- A relation that goes from a good place to finitely many good places, each below it in a
well-founded order, reaches finitely many places from a good place. -/
theorem closure_finite {β : Type} [LT β] (hwf : WellFounded (α := β) (· < ·)) (f : Place → β)
    {r : Place → Place → Prop}
    (hstep : ∀ a b, GoodP w A a → r a b → GoodP w A b ∧ f b < f a)
    (hfin : ∀ a, GoodP w A a → {b | r a b}.Finite) :
    ∀ a, GoodP w A a → {b | Relation.ReflTransGen r a b}.Finite := by
  intro a
  induction a using (InvImage.wf f hwf).induction with
  | _ a ih =>
    intro hg
    have hU : {b | Relation.ReflTransGen r a b} ⊆
        {a} ∪ ⋃ a₁ ∈ {b | r a b}, {b | Relation.ReflTransGen r a₁ b} := by
      intro b hb
      rcases rtg_head hb with rfl | ⟨a₁, h₁, hc⟩
      · exact Or.inl rfl
      · exact Or.inr (Set.mem_biUnion h₁ hc)
    refine ((Set.finite_singleton a).union ((hfin a hg).biUnion fun a₁ h₁ => ?_)).subset hU
    have hp := hstep a a₁ hg h₁
    exact ih a₁ hp.2 hp.1

theorem closure_good {r : Place → Place → Prop}
    (hstep : ∀ a b, GoodP w A a → r a b → GoodP w A b) {a b : Place} (hg : GoodP w A a)
    (h : Relation.ReflTransGen r a b) : GoodP w A b := by
  induction h with
  | refl => exact hg
  | tail _ hr ih => exact hstep _ _ ih hr

/-- **The places whose records `query` asks for from a good place are finitely many**, and good. -/
theorem demRaw_finite (E : Env w A L) (hch : ClassChoice w ch) {π₀ : Place} (hg : GoodP w A π₀) :
    {σ | DemRaw w ch π₀ σ}.Finite :=
  closure_finite wellFounded_lt (ν w A) (fun _ _ ha h => step_props E hch ha h)
    (fun _ ha => step_finite E hch ha) π₀ hg

theorem demRaw_good (E : Env w A L) (hch : ClassChoice w ch) {π₀ σ : Place} (hg : GoodP w A π₀)
    (h : DemRaw w ch π₀ σ) : GoodP w A σ :=
  closure_good (fun _ _ ha h => (step_props E hch ha h).1) hg h

/-- **The canonical places whose records `query` computes from a good place are finitely many.** -/
theorem demCanon_finite (E : Env w A L) (hch : ClassChoice w ch) {π₀ : Place}
    (hg : GoodP w A π₀) : {π | DemCanon w ch π₀ π}.Finite := by
  refine ((demRaw_finite E hch hg).biUnion fun ρ _ => canon_finite (w := w) (ch := ch) 0 ρ).subset ?_
  rintro π ⟨ρ, hρ, hc⟩
  exact Set.mem_biUnion hρ hc

/-- One step of `must` from a good place goes to finitely many good places below it in `μ`. -/
theorem mustStep_props (E : Env w A L) (hch : ClassChoice w ch) {ρ σ : Place} (hg : GoodP w A ρ)
    (h : MustStep w ch ρ σ) : GoodP w A σ ∧ μ w A σ < μ w A ρ := by
  obtain ⟨π, hc, hn⟩ := h
  obtain ⟨c1, c2, -, -⟩ := canon_props E hch hc
  obtain ⟨hg', hlt⟩ := mustNeeds_props E (c1.mpr hg) hn
  exact ⟨hg', c2 ▸ hlt⟩

theorem mustStep_finite (E : Env w A L) (hch : ClassChoice w ch) {ρ : Place} (hg : GoodP w A ρ) :
    {σ | MustStep w ch ρ σ}.Finite := by
  refine ((canon_finite 0 ρ).biUnion fun π hπ =>
    mustNeeds_finite E ((canon_props E hch hπ).1.mpr hg)).subset ?_
  rintro σ ⟨π, hc, hn⟩
  exact Set.mem_biUnion hc hn

/-- **The places whose records `must` asks for from a good place are finitely many.** -/
theorem mustDem_finite (E : Env w A L) (hch : ClassChoice w ch) {π₀ : Place} (hg : GoodP w A π₀) :
    {σ | MustDem w ch π₀ σ}.Finite := by
  have hM : {ρ | Relation.ReflTransGen (MustStep w ch) π₀ ρ}.Finite :=
    closure_finite wellFounded_lt (μ w A) (fun _ _ ha h => mustStep_props E hch ha h)
      (fun _ ha => mustStep_finite E hch ha) π₀ hg
  refine (hM.biUnion fun ρ hρ => demRaw_finite E hch
    (closure_good (fun _ _ ha h => (mustStep_props E hch ha h).1) hg hρ)).subset ?_
  rintro σ ⟨ρ, hρ, hd⟩
  exact Set.mem_biUnion hρ hd

/-! ## Both worlds -/

variable {c : Ctx} {es : List Entry} {e : Entry}

theorem env_widening (hS : Setup c A L) : Env (c.widening A L) A L where
  hyp := TS.hyp_widening hS _
  ranked := ranked_widening hS _
  branch := QueryFinite.finW_branch hS
  wlaws h := wlaws_widening hS h
  scope := hS.ann ▸ hS.planned.haccepted.hscope
  shaped := hS.ann ▸ hS.planned.haccepted.hshaped
  ann := hS.ann
  openKey _ hk := hk.2.2
  typed := hS.planned.haccepted.htyped

theorem env_accepting (hS : Setup c A L) : Env (c.accepting A L) A L where
  hyp := TS.hyp_accepting hS _
  ranked := ranked_accepting hS _
  branch := QueryFinite.finW_branchA hS
  wlaws h := wlaws_accepting h
  scope := hS.ann ▸ hS.planned.haccepted.hscope
  shaped := hS.ann ▸ hS.planned.haccepted.hshaped
  ann := hS.ann
  openKey _ hk := hk
  typed := hS.planned.haccepted.htyped

/-- **G1 for the demand, the widening world**: from the place of an entry of an answer, the places
whose records `query` asks for, the canonical places it computes, and the places whose records
`must` asks for are finitely many. -/
theorem demand_finite_widening (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.widening A L) ch) :
    {σ | DemRaw (c.widening A L) ch e.place σ}.Finite ∧
      {π | DemCanon (c.widening A L) ch e.place π}.Finite ∧
      {σ | MustDem (c.widening A L) ch e.place σ}.Finite :=
  have hg := answer_good_widening hS _ hT e he
  ⟨demRaw_finite (env_widening hS) hch hg, demCanon_finite (env_widening hS) hch hg,
    mustDem_finite (env_widening hS) hch hg⟩

/-- **G1 for the demand, the accepting world.** -/
theorem demand_finite_accepting (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hch : ClassChoice (c.accepting A L) ch) :
    {σ | DemRaw (c.accepting A L) ch e.place σ}.Finite ∧
      {π | DemCanon (c.accepting A L) ch e.place π}.Finite ∧
      {σ | MustDem (c.accepting A L) ch e.place σ}.Finite :=
  have hg := answer_good_accepting hS _ hT e he
  ⟨demRaw_finite (env_accepting hS) hch hg, demCanon_finite (env_accepting hS) hch hg,
    mustDem_finite (env_accepting hS) hch hg⟩

end Demand

end Lemma.Ir
