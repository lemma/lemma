module
public import Proofs.Query.RustWorldEnsure7
public import Proofs.Query.RustWorldModel

/-! Part C9a of goal 5, run 5: **`ensure` for the places that the run asks for, and the induction
on `ν` that joins it with `compute`.**

1. The premises of `ensure_spec` on the places asked for (`AskOk`: they stay asked for under a
   larger table, the steps of `advance` stay asked for and go lower in `ν`, the places on the stack
   are in a finite set, and the model of `canonicalize` holds) are proven for the run of an entry of
   `query` (**`askOk_query`**: `Asked`, the widening world) and of `must` (**`askOk_must`**:
   `AskedM`, the accepting world). So `ensure` finishes a place asked for when `compute` is right
   (**`ensure_asked_spec`**, **`ensure_askedM_spec`**: `EnsureAt`).

2. `compute` runs `ensure` (through `World::record`) for places that the place demands, lower in
   `ν`. So `compute` and `ensure` are proven together, by induction on the rank of a place in the
   finite set `D` (`rk`: the places of `D` lower in `ν`). Part C9b proves the step
   (**`ComputeStep`**): `compute` of a place of rank `n` is right (`ComputeAt`, with the bound
   `gcs n`), given that `ensure` is right for every place of a lower rank (`EnsureAt`, with the
   bound `gcs m` for a rank at most `m < n`). From the step, `compute` is right for every place
   (**`computeAt_all`**) and `ensure` finishes every place asked for, with no premise on `compute`
   (**`ensureAt_all`**; **`ensure_asked_step`**, **`ensure_askedM_step`** for the two runs). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon

open Lemma.Ir.FramesSitedProof

variable {w : World} {A : Annotations} {L : Limits}

/-! ## The places asked for -/

/-- What `ensure_spec` needs of the places asked for (`Ask`) under the tables of `G`, with the
finite set `D` of the places that may be on the stack. -/
structure AskOk (w : World) (A : Annotations) (wid : Bool) (G : List Key → Prop)
    (Ask : List Key → Place → Prop) (D : Finset Place) : Prop where
  mono : ∀ T T' σ, T <+: T' → Ask T σ → Ask T' σ
  steps : AskSteps w A G Ask
  inD : ∀ T σ, G T → OnStack w Ask T σ → σ ∈ D
  model : ∀ T ρ, G T → Ask T ρ →
    ∃ H : List Key → Prop, CanonModel w wid H ρ ∧ H T ∧ ∀ T', H T' → G T'

theorem askedMust_prefix {T T' : List Key} (hp : T <+: T') {π₀ σ : Place}
    (h : AskedMust w T π₀ σ) : AskedMust w T' π₀ σ := by
  induction h with
  | entry => exact .entry
  | need _ hd hn ih => exact .need ih (done_prefix hp hd) hn

theorem askedM_prefix {T T' : List Key} (hp : T <+: T') {π₀ σ : Place} (h : AskedM w T π₀ σ) :
    AskedM w T' π₀ σ :=
  let ⟨ρ, h1, h2⟩ := h
  ⟨ρ, askedMust_prefix hp h1, asked_prefix hp h2⟩

section Runs

variable {c : Lemma.Ir.Ctx} {es : List Lemma.Ir.Entry} {e : Lemma.Ir.Entry}

/-- The places that the run of the entry `e` of `query` asks for. -/
abbrev QAsk (c : Lemma.Ir.Ctx) (A : Annotations) (L : Limits) (e : Lemma.Ir.Entry) :
    List Key → Place → Prop :=
  fun T ρ => Asked (c.widening A L) T e.place ρ

/-- The tables of the run of the entry `e` of `query`. -/
abbrev QRun (c : Lemma.Ir.Ctx) (A : Annotations) (L : Limits) (e : Lemma.Ir.Entry) :
    List Key → Prop :=
  Demand.Run (c.widening A L) (QAsk c A L e)

/-- The places that may be on the stack of `ensure` over the run of the entry `e` of `query`. -/
noncomputable def QD (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : Finset Place :=
  (stack_finite_query hS hT he).toFinset

/-- **The steps of `advance` in the run of `query`**: a place on the walk of a place asked for is
asked for and lower; a canonical place is as high; what a canonical place demands is asked for and
lower. -/
theorem askSteps_query (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : AskSteps (c.widening A L) A (QRun c A L e) (QAsk c A L e) := by
  have E := env_widening hS
  have hgF : ∀ T, QRun c A L e T → GoodP (c.widening A L) A e.place ∧
      HoldF (Region (c.widening A L)) e.place.frame := fun T hR =>
    (asked_query hS hT he).1 T (run_query hS hT he hR).1 e.place .entry
  refine ⟨fun T ρ π σ s n hR hρ hl hf hw => ?_, fun T ρ c' hR hρ hd => ?_,
    fun T ρ c' σ hR hρ hd _ hq => ?_⟩
  · obtain ⟨hg, hF⟩ := hgF T hR
    exact ⟨.walk hρ hl hf hw, (lower_walk E (run_query hS hT he hR).1 hg hF hρ hl hf hw).2⟩
  · obtain ⟨hg, hF⟩ := hgF T hR
    exact (same_canon E (run_query hS hT he hR).1 hg hF hρ hd).2
  · obtain ⟨hg, hF⟩ := hgF T hR
    obtain ⟨hG, hch, -, -, -, hcan, -⟩ := run_query hS hT he hR
    have hgc := (same_canon E hG hg hF hρ hd).1
    exact ⟨.demand hρ hd hq, (step_props E hch hgc (Or.inl ⟨_, (hcan ρ c' hρ hd).2, hq⟩)).2⟩

/-- **The places asked for in the run of `query` are as `ensure_spec` needs them.** -/
theorem askOk_query (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) :
    AskOk (c.widening A L) A true (QRun c A L e) (QAsk c A L e) (QD hS hT he) where
  mono _ _ _ hp h := asked_prefix hp h
  steps := askSteps_query hS hT he
  inD T _ hG hσ := (Set.Finite.mem_toFinset _).mpr ⟨T, hG, hσ⟩
  model _ ρ hG hρ := ⟨_, canonModel_query hS hT he ρ, ⟨hG, hρ⟩, fun _ h => h.1⟩

/-- The places that the run of the entry `e` of `must` asks for. -/
abbrev MAsk (c : Lemma.Ir.Ctx) (A : Annotations) (L : Limits) (e : Lemma.Ir.Entry) :
    List Key → Place → Prop :=
  fun T ρ => AskedM (c.accepting A L) T e.place ρ

/-- The tables of the run of the entry `e` of `must`. -/
abbrev MRun (c : Lemma.Ir.Ctx) (A : Annotations) (L : Limits) (e : Lemma.Ir.Entry) :
    List Key → Prop :=
  Demand.Run (c.accepting A L) (MAsk c A L e)

/-- What the run of `must` asks for is good and of a region, and finitely many places. -/
theorem asked_must (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) :
    (∀ T, GoodMet (c.accepting A L) T → ∀ ρ, AskedM (c.accepting A L) T e.place ρ →
      GoodP (c.accepting A L) A ρ ∧ HoldF (Region (c.accepting A L)) ρ.frame) ∧
    (∀ T, GoodMet (c.accepting A L) T → {ρ | AskedM (c.accepting A L) T e.place ρ}.Finite) := by
  have E := env_accepting hS
  have hg : GoodP (c.accepting A L) A e.place :=
    Lemma.Ir.QueryDepthW.Rank.answer_good_accepting hS _ hT e he
  have hF := entry_region_accepting hS hT he
  refine ⟨fun T hG ρ hρ => ?_, fun T hG => ?_⟩
  · have hch := firstMet_choice E (goodMet_roots hG)
    obtain ⟨ρ0, h1, h2⟩ := hρ
    obtain ⟨hg0, hF0⟩ := mustChain_region E hG hch hg hF (askedMust_chain E hG hg hF h1)
    exact (asked_good E hG hg0 hF0 h2).2
  · have hch := firstMet_choice E (goodMet_roots hG)
    exact (mustDem_finite E hch hg).subset fun ρ hρ => askedM_mustDem E hG hg hF hρ

/-- **The places on the stack of `ensure` over the run of an entry of `must` are finitely many.** -/
theorem stack_finite_must (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) :
    {σ | ∃ T, MRun c A L e T ∧ OnStack (c.accepting A L) (MAsk c A L e) T σ}.Finite :=
  stack_finite (env_accepting hS) (asked_must hS hT he).1 (asked_must hS hT he).2

/-- The places that may be on the stack of `ensure` over the run of the entry `e` of `must`. -/
noncomputable def MD (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : Finset Place :=
  (stack_finite_must hS hT he).toFinset

/-- **The steps of `advance` in the run of `must`.** -/
theorem askSteps_must (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) : AskSteps (c.accepting A L) A (MRun c A L e) (MAsk c A L e) := by
  have E := env_accepting hS
  have hg : GoodP (c.accepting A L) A e.place :=
    Lemma.Ir.QueryDepthW.Rank.answer_good_accepting hS _ hT e he
  have hF := entry_region_accepting hS hT he
  have hgF : ∀ T ρ0, GoodMet (c.accepting A L) T → AskedMust (c.accepting A L) T e.place ρ0 →
      GoodP (c.accepting A L) A ρ0 ∧ HoldF (Region (c.accepting A L)) ρ0.frame := fun T ρ0 hG h1 =>
    mustChain_region E hG (firstMet_choice E (goodMet_roots hG)) hg hF
      (askedMust_chain E hG hg hF h1)
  refine ⟨fun T ρ π σ s n hR hρ hl hf hw => ?_, fun T ρ c' hR hρ hd => ?_,
    fun T ρ c' σ hR hρ hd _ hq => ?_⟩
  · have hG := (run_must hS hT he hR).1
    obtain ⟨ρ0, h1, h2⟩ := hρ
    obtain ⟨hg0, hF0⟩ := hgF T ρ0 hG h1
    exact ⟨⟨ρ0, h1, .walk h2 hl hf hw⟩, (lower_walk E hG hg0 hF0 h2 hl hf hw).2⟩
  · have hG := (run_must hS hT he hR).1
    obtain ⟨ρ0, h1, h2⟩ := hρ
    obtain ⟨hg0, hF0⟩ := hgF T ρ0 hG h1
    exact (same_canon E hG hg0 hF0 h2 hd).2
  · obtain ⟨hG, hch, -, -, -, hcan, -⟩ := run_must hS hT he hR
    have hcc := (hcan ρ c' hρ hd).2
    obtain ⟨ρ0, h1, h2⟩ := hρ
    obtain ⟨hg0, hF0⟩ := hgF T ρ0 hG h1
    have hgc := (same_canon E hG hg0 hF0 h2 hd).1
    exact ⟨⟨ρ0, h1, .demand h2 hd hq⟩, (step_props E hch hgc (Or.inl ⟨_, hcc, hq⟩)).2⟩

/-- **The places asked for in the run of `must` are as `ensure_spec` needs them.** -/
theorem askOk_must (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) :
    AskOk (c.accepting A L) A false (MRun c A L e) (MAsk c A L e) (MD hS hT he) where
  mono _ _ _ hp h := askedM_prefix hp h
  steps := askSteps_must hS hT he
  inD T _ hG hσ := (Set.Finite.mem_toFinset _).mpr ⟨T, hG, hσ⟩
  model _ ρ hG hρ := ⟨_, canonModel_must hS hT he ρ, ⟨hG, hρ⟩, fun _ h => h.1⟩

end Runs

/-! ## `ensure` of one place -/

section Joint

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {wid : Bool}
  {G : List Key → Prop} {Ask : List Key → Place → Prop} {D : Finset Place}

/-- **`ensure` is right for the entry `π`** (the statement of `ensure_spec` for one place, in a
world of the context `ctx`): from a world of the model under a table of `G` with `π` asked for,
the places waiting higher than `π` and no place wanted, with room, it gives the id of `π`,
finished, in a world of the model under a larger table of `G`; it keeps the finished places, the
decisions and the places waiting, leaves no place wanted, and keeps the load, the roots met and the
table `reached` within `(ensH gc)^[ensN |D|]` of the start. -/
def EnsureAt (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (wid : Bool) (gc : Nat → Nat) (G : List Key → Prop)
    (Ask : List Key → Place → Prop) (D : Finset Place) (π : Place) : Prop :=
  ∀ (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (p : eval.outcome.Place), W0.ctx = ctx → RequestRep heap0 ctx.request w.ctx.req →
    WfHeap nodes heap0 → WorldRep nodes heap0 W0 w wid ps0 T0 → G T0 →
    PlaceRep nodes heap0 p π → Ask T0 π →
    (∀ (i : Nat) (σ : Place), W0.waiting.val[i]? = some true → ps0[i]? = some σ →
      ν w A π < ν w A σ) →
    W0.wanted.val = [] →
    (ensH gc)^[ensN D.card] (load W0 heap0 ps0 + 2 + T0.length +
      W0.reached.entries.val.length) + 3 ≤ Usize.max →
    eval.query.world.World.ensure W0 heap0 p ⦃ r =>
      HeapExtends heap0 r.2.2 ∧ WfHeap nodes r.2.2 ∧ r.2.1.ctx = W0.ctx ∧ KeepsW W0 r.2.1 ∧
      r.2.1.wanted.val = [] ∧
      ∃ ps T, ps0 <+: ps ∧ T0 <+: T ∧ G T ∧ WorldRep nodes r.2.2 r.2.1 w wid ps T ∧
        ps[r.1.val]? = some π ∧ r.2.1.finished.val[r.1.val]? = some true ∧
        load r.2.1 r.2.2 ps + T.length + r.2.1.reached.entries.val.length ≤
          (ensH gc)^[ensN D.card] (load W0 heap0 ps0 + 2 + T0.length +
            W0.reached.entries.val.length) ⦄

/-- `ensure` is right for a place when `compute` is right for the places at most as high that it
computes (`ensure_spec`, with the premises on the places asked for as `AskOk`). -/
theorem ensureAt_of (hn : WfExprs nodes) (E : Demand.Env w A L) {gc : Nat → Nat}
    (hgc : Monotone gc) {π : Place}
    (hC : ComputeSpec nodes ctx w A wid gc G (CompP w A Ask π))
    (hwalk : WalkSpec nodes ctx w wid kidsG) (hsite : SiteSpec nodes ctx w)
    (hA : AskOk w A wid G Ask D) : EnsureAt nodes ctx w A wid gc G Ask D π := by
  intro W0 heap0 ps0 T0 p hctx hreq hw h hG hp hAsk hwait hwant hroom
  subst hctx
  exact ensure_spec hn E hgc hC hwalk hsite hA.mono hA.steps hA.inD hA.model hw h hreq hG hp hAsk
    hwait hwant hroom

/-! ## The rank of a place -/

/-- The rank of a place in `D`: the places of `D` lower in `ν`. -/
noncomputable def rk (w : World) (A : Annotations) (D : Finset Place) (π : Place) : Nat :=
  (D.filter fun σ => ν w A σ < ν w A π).card

theorem rk_mono {σ π : Place} (h : ν w A σ ≤ ν w A π) : rk w A D σ ≤ rk w A D π := by
  unfold rk
  refine Finset.card_le_card fun τ hτ => ?_
  rw [Finset.mem_filter] at hτ ⊢
  exact ⟨hτ.1, lt_of_lt_of_le hτ.2 h⟩

/-- A place of `D` lower in `ν` has a lower rank. -/
theorem rk_lt {σ π : Place} (hσ : σ ∈ D) (h : ν w A σ < ν w A π) : rk w A D σ < rk w A D π := by
  unfold rk
  refine Finset.card_lt_card ⟨fun τ hτ => ?_, fun hsub => ?_⟩
  · rw [Finset.mem_filter] at hτ ⊢
    exact ⟨hτ.1, lt_trans hτ.2 h⟩
  · have := hsub (Finset.mem_filter.mpr ⟨hσ, h⟩)
    rw [Finset.mem_filter] at this
    exact lt_irrefl _ this.2

/-! ## The joint statement -/

/-- **`compute` is right for the place `π`** with the bound `gc`: `ComputeSpec` for `π` alone, the
canonical place of a place asked for under the table (so what it demands is asked for:
`Asked.demand`). -/
def ComputeAt (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (wid : Bool) (gc : Nat → Nat) (G : List Key → Prop)
    (Ask : List Key → Place → Prop) (π : Place) : Prop :=
  ComputeSpec nodes ctx w A wid gc G (fun T σ => σ = π ∧ ∃ ρ, Ask T ρ ∧ Done w T ρ σ)

/-- `ComputeSpec` with a larger bound and for fewer places. -/
theorem computeSpec_mono {gc gc' : Nat → Nat} {P P' : List Key → Place → Prop}
    (hle : ∀ x, gc x ≤ gc' x) (hP : ∀ T π, P' T π → P T π)
    (h : ComputeSpec nodes ctx w A wid gc G P) : ComputeSpec nodes ctx w A wid gc' G P' := by
  intro W heap ps T p π hctx hreq hw hr hG hp hmem hd hPπ hwait hwant hroom
  have hl := hle (load W heap ps)
  refine spec_mono (h W heap ps T p π hctx hreq hw hr hG hp hmem hd (hP T π hPπ) hwait hwant
    (by omega)) fun y hy => ?_
  obtain ⟨r, W', heap'⟩ := y
  dsimp only at hy ⊢
  obtain ⟨h1, h2, h3, h4, ps', T', h5, h6, h7, h8, h9, h10, h11⟩ := hy
  refine ⟨h1, h2, h3, h4, ps', T', h5, h6, h7, h8, h9.trans hl, by omega, ?_⟩
  cases r with
  | Ok rc => exact h11
  | Err q =>
    obtain ⟨σ, a1, a2, a3, a4, a5⟩ := h11
    exact ⟨σ, a1, a2, a3, a4.trans hl, a5⟩

/-- **The step that part C9b proves**: `compute` of a place `π` of `D` of rank `n`, with the bound
`gcs n`, given `ensure` for every place of a rank at most `m < n`, with the bound `gcs m` (a place
that `π` demands is in `D` and lower in `ν`, so of a lower rank, `rk_lt`; the places waiting are at
least as high as `π`, `WaitLe`, so higher than it). -/
def ComputeStep (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (wid : Bool) (G : List Key → Prop) (Ask : List Key → Place → Prop)
    (D : Finset Place) (gcs : Nat → Nat → Nat) : Prop :=
  ∀ (n : Nat) (π : Place), π ∈ D → rk w A D π = n →
    (∀ (m : Nat) (σ : Place), m < n → rk w A D σ ≤ m →
      EnsureAt nodes ctx w A wid (gcs m) G Ask D σ) →
    ComputeAt nodes ctx w A wid (gcs n) G Ask π

/-- `compute` right for every place of a rank at most `n` is `ComputeSpec` for the `ensure` of an
entry of a rank at most `n`. -/
theorem computeSpec_of_at {gc : Nat → Nat} {n : Nat}
    (h : ∀ τ, rk w A D τ ≤ n → ComputeAt nodes ctx w A wid gc G Ask τ) {π : Place}
    (hπ : rk w A D π ≤ n) : ComputeSpec nodes ctx w A wid gc G (CompP w A Ask π) := by
  intro W heap ps T p τ hctx hreq hw hr hG hp hmem hd hP hwait hwant hroom
  exact h τ ((rk_mono hP.1).trans hπ) W heap ps T p τ hctx hreq hw hr hG hp hmem hd ⟨rfl, hP.2⟩
    hwait hwant hroom

variable {gcs : Nat → Nat → Nat}

/-- **The induction**: from the step, `compute` is right for every place of a rank at most `n`,
with the bound `gcs n`. -/
theorem computeAt_all (hn : WfExprs nodes) (E : Demand.Env w A L) (hmono : ∀ n, Monotone (gcs n))
    (hlev : ∀ m n, m ≤ n → ∀ x, gcs m x ≤ gcs n x)
    (hwalk : WalkSpec nodes ctx w wid kidsG) (hsite : SiteSpec nodes ctx w)
    (hA : AskOk w A wid G Ask D) (hstep : ComputeStep nodes ctx w A wid G Ask D gcs) :
    ∀ n π, rk w A D π ≤ n → ComputeAt nodes ctx w A wid (gcs n) G Ask π := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hens : ∀ (m : Nat) (σ : Place), m < n → rk w A D σ ≤ m →
        EnsureAt nodes ctx w A wid (gcs m) G Ask D σ := fun m σ hm hσ =>
      ensureAt_of hn E (hmono m) (computeSpec_of_at (ih m hm) hσ) hwalk hsite hA
    intro π hπ
    rcases Nat.lt_or_ge (rk w A D π) n with hlt | hge
    · exact computeSpec_mono (hlev _ _ hlt.le) (fun _ _ h => h) (ih _ hlt π le_rfl)
    · have e : rk w A D π = n := le_antisymm hπ hge
      intro W heap ps T p τ hctx hreq hw hr hG hp hmem hd hP hwait hwant hroom
      obtain ⟨hτ, ρ, hρ, hdρ⟩ := hP
      subst hτ
      have hD : τ ∈ D := hA.inD T τ hG (Or.inr ⟨ρ, hρ, hdρ⟩)
      exact hstep n τ hD e hens W heap ps T p τ hctx hreq hw hr hG hp hmem hd ⟨rfl, ρ, hρ, hdρ⟩
        hwait hwant hroom

/-- **`ensure` finishes every place asked for, from the step alone** (no premise on `compute`),
with the bound of the rank of the place. -/
theorem ensureAt_all (hn : WfExprs nodes) (E : Demand.Env w A L) (hmono : ∀ n, Monotone (gcs n))
    (hlev : ∀ m n, m ≤ n → ∀ x, gcs m x ≤ gcs n x)
    (hwalk : WalkSpec nodes ctx w wid kidsG) (hsite : SiteSpec nodes ctx w)
    (hA : AskOk w A wid G Ask D) (hstep : ComputeStep nodes ctx w A wid G Ask D gcs) (π : Place) :
    EnsureAt nodes ctx w A wid (gcs (rk w A D π)) G Ask D π :=
  ensureAt_of hn E (hmono _)
    (computeSpec_of_at (computeAt_all hn E hmono hlev hwalk hsite hA hstep _) le_rfl) hwalk hsite hA

end Joint

/-! ## The two runs -/

section Specs

variable {nodes : List ir.program.Node} {ctx : eval.context.Ctx} {c : Lemma.Ir.Ctx}
  {es : List Lemma.Ir.Entry} {e : Lemma.Ir.Entry} {gc : Nat → Nat} {gcs : Nat → Nat → Nat}

/-- **`World::ensure` finishes a place that the run of `query` asks for**, when `compute` is right
(`ensure_spec` with the premises on `Asked` proven). -/
theorem ensure_asked_spec (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hn : WfExprs nodes) (hgc : Monotone gc) {π : Place}
    (hC : ComputeSpec nodes ctx (c.widening A L) A true gc (QRun c A L e)
      (CompP (c.widening A L) A (QAsk c A L e) π))
    (hwalk : WalkSpec nodes ctx (c.widening A L) true kidsG)
    (hsite : SiteSpec nodes ctx (c.widening A L)) :
    EnsureAt nodes ctx (c.widening A L) A true gc (QRun c A L e) (QAsk c A L e) (QD hS hT he) π :=
  ensureAt_of hn (env_widening hS) hgc hC hwalk hsite (askOk_query hS hT he)

/-- **`World::ensure` finishes a place that the run of `must` asks for**, when `compute` is
right. -/
theorem ensure_askedM_spec (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hn : WfExprs nodes) (hgc : Monotone gc) {π : Place}
    (hC : ComputeSpec nodes ctx (c.accepting A L) A false gc (MRun c A L e)
      (CompP (c.accepting A L) A (MAsk c A L e) π))
    (hwalk : WalkSpec nodes ctx (c.accepting A L) false kidsG)
    (hsite : SiteSpec nodes ctx (c.accepting A L)) :
    EnsureAt nodes ctx (c.accepting A L) A false gc (MRun c A L e) (MAsk c A L e) (MD hS hT he) π :=
  ensureAt_of hn (env_accepting hS) hgc hC hwalk hsite (askOk_must hS hT he)

/-- **`World::ensure` finishes a place that the run of `query` asks for, from the step of
`compute`** (part C9b), with the bound of the rank of the place. -/
theorem ensure_asked_step (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hn : WfExprs nodes) (hmono : ∀ n, Monotone (gcs n))
    (hlev : ∀ m n, m ≤ n → ∀ x, gcs m x ≤ gcs n x)
    (hwalk : WalkSpec nodes ctx (c.widening A L) true kidsG)
    (hsite : SiteSpec nodes ctx (c.widening A L))
    (hstep : ComputeStep nodes ctx (c.widening A L) A true (QRun c A L e) (QAsk c A L e)
      (QD hS hT he) gcs) (π : Place) :
    EnsureAt nodes ctx (c.widening A L) A true (gcs (rk (c.widening A L) A (QD hS hT he) π))
      (QRun c A L e) (QAsk c A L e) (QD hS hT he) π :=
  ensureAt_all hn (env_widening hS) hmono hlev hwalk hsite (askOk_query hS hT he) hstep π

/-- **`World::ensure` finishes a place that the run of `must` asks for, from the step of
`compute`**, with the bound of the rank of the place. -/
theorem ensure_askedM_step (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) (hn : WfExprs nodes) (hmono : ∀ n, Monotone (gcs n))
    (hlev : ∀ m n, m ≤ n → ∀ x, gcs m x ≤ gcs n x)
    (hwalk : WalkSpec nodes ctx (c.accepting A L) false kidsG)
    (hsite : SiteSpec nodes ctx (c.accepting A L))
    (hstep : ComputeStep nodes ctx (c.accepting A L) A false (MRun c A L e) (MAsk c A L e)
      (MD hS hT he) gcs) (π : Place) :
    EnsureAt nodes ctx (c.accepting A L) A false (gcs (rk (c.accepting A L) A (MD hS hT he) π))
      (MRun c A L e) (MAsk c A L e) (MD hS hT he) π :=
  ensureAt_all hn (env_accepting hS) hmono hlev hwalk hsite (askOk_must hS hT he) hstep π

end Specs

end Lemma.Link.QueryWorld
