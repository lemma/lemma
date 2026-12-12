module

public import Proofs.Query.RustAStepUnfold
public import Proofs.Query.RustSearchErrRead

/-! Part C7c of goal 5: **the branches of `abstract_step` that search**, and the element.

- `missed_notMem`: a place that a leaf of the search misses has no set given.
- `astep_element_spec`: at an element `abstract_step` gives the empty result, which is `AStepOk`
  (no rule of `AStep` applies at an element).
- `astep_search_spec`: at a searched place that is neither a projection nor `and`/`or`
  (`search_rule`).
- `astep_project_spec`: at a projection (`project_rule`).

Each gives `AStepFull`: `AStepPost` and, on an error, `AStepErrPost` (part OE), from the error reads
of part EP (`searchEnv_errPost`, `projectErr_errPost`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin
open Lemma.Link.QuerySearch
open Classical

/-- The post of `abstract_step` with the post of its error: `AStepPost`, and on `Err q` the
error and the places added to `more` as `AStepErrPost`. -/
abbrev AStepFull (nodes : List ir.program.Node) (w : World) (ps : List Place) (π : Place)
    (heap : eval.heap.Heap) (more : alloc.vec.Vec eval.outcome.Place)
    (r : (core.result.Result eval.query.astep.AResult eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place) : Prop :=
  AStepPost nodes w ps π heap more r ∧
    ∀ q, r.1 = .Err q → AStepErrPost nodes w π r.2.1 more r.2.2.2 q

/-- **The growth of one run of `abstract_step`** (sl-run-3, the additive room): the heap gains at
most `D` cells and `more` at most `D` places. -/
def AStepGrow (heap : eval.heap.Heap) (more : alloc.vec.Vec eval.outcome.Place) (D : Nat)
    (r : (core.result.Result eval.query.astep.AResult eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place) : Prop :=
  r.2.1.cells.val.length ≤ heap.cells.val.length + D ∧ r.2.2.2.val.length ≤ more.val.length + D

theorem AStepGrow.mono {heap : eval.heap.Heap} {more : alloc.vec.Vec eval.outcome.Place}
    {D D' : Nat} {r : (core.result.Result eval.query.astep.AResult eval.outcome.Place) ×
      eval.heap.Heap × eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place}
    (h : AStepGrow heap more D r) (hD : D ≤ D') : AStepGrow heap more D' r :=
  ⟨by have := h.1; omega, by have := h.2; omega⟩

/-- **The growth of one run of `abstract_step` against the objects `S`** (sl-run-18, the Grow
form): the heap gains at most `D` cells besides the objects of `S` it did not hold before
(`Grow`), and `more` at most `D` places. -/
def AStepGrowS (nodes : List ir.program.Node) (S : List RoomLedger.SObj) (heap : eval.heap.Heap)
    (more : alloc.vec.Vec eval.outcome.Place) (D : Nat)
    (r : (core.result.Result eval.query.astep.AResult eval.outcome.Place) × eval.heap.Heap ×
      eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place) : Prop :=
  Grow nodes S D heap r.2.1 ∧ r.2.2.2.val.length ≤ more.val.length + D

theorem AStepGrowS.mono {nodes : List ir.program.Node} {S : List RoomLedger.SObj}
    {heap : eval.heap.Heap} {more : alloc.vec.Vec eval.outcome.Place}
    {D D' : Nat} {r : (core.result.Result eval.query.astep.AResult eval.outcome.Place) ×
      eval.heap.Heap × eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place}
    (h : AStepGrowS nodes S heap more D r) (hD : D ≤ D') : AStepGrowS nodes S heap more D' r :=
  ⟨grow_mono_c h.1 hD, by have := h.2; omega⟩

/-- The absolute growth is the growth against any objects. -/
theorem AStepGrow.toS {nodes : List ir.program.Node} {S : List RoomLedger.SObj}
    {heap : eval.heap.Heap} {more : alloc.vec.Vec eval.outcome.Place}
    {D : Nat} {r : (core.result.Result eval.query.astep.AResult eval.outcome.Place) ×
      eval.heap.Heap × eval.query.table.DepthTable × alloc.vec.Vec eval.outcome.Place}
    (hx : HeapExtends heap r.2.1) (h : AStepGrow heap more D r) : AStepGrowS nodes S heap more D r :=
  ⟨grow_of_len hx h.1, h.2⟩

/-- A place that a leaf of the search misses has no set given. -/
theorem missed_notMem {L : LoopEnv} {V : List LFrame → Prop} {q : Place} (h : Missed L.K V q) :
    q ∉ L.ps := by
  obtain ⟨gs, -, hk⟩ := h
  simp only [LoopEnv.K, kindOf] at hk
  split at hk
  · cases hk
  · rename_i q' _
    split at hk
    · split at hk <;> cases hk
    · cases hk
      assumption

/-- The error of the search is an error of `abstract_step`. -/
theorem astepErr_of_search {L : LoopEnv} {more more' : alloc.vec.Vec eval.outcome.Place}
    {heap' : eval.heap.Heap} {q : eval.outcome.Place}
    (h : ∃ π ms tl, PlaceRep L.nodes heap' q π ∧ (π :: ms).Nodup ∧
      (∀ x, x ∈ π :: ms ↔ Missed L.K (fun gs => Reach L.K gs ∧ (L.K gs).IsLeaf) x) ∧
      more'.val = more.val ++ tl ∧ List.Forall₂ (PlaceRep L.nodes heap') tl ms ∧ tl.length < L.T) :
    AStepErr L.nodes L.ps heap' more more' q := by
  obtain ⟨σ, ms, tl, hq, hnd, hiff, hm, htl, -⟩ := h
  exact ⟨σ, tl, ms, hq, missed_notMem ((hiff σ).mp List.mem_cons_self), hm, htl,
    fun σ' h' => missed_notMem ((hiff σ').mp (List.mem_cons_of_mem _ h')), hnd⟩

/-- A place given has the rep of its record among the reps given. -/
theorem repRep_of_mem {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    (h : ReadRepsRep nodes heap rr ps R) {ρ : Place} (hρ : ρ ∈ ps) :
    ∃ r, RepRep nodes heap r (R ρ).rep := by
  obtain ⟨r, -, hr⟩ := forall₂_mem_right' h.2 hρ
  exact ⟨r, hr⟩

/-- The places of a member of the instances of a rep of the Rust: each once. -/
theorem memberPlaces_nodup {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hw : WfHeap nodes heap) {P : Program} {lab : Nat} {C : ARep}
    (h : ∃ r, RepRep nodes heap r C) : (memberPlaces P lab C).Nodup := by
  obtain ⟨r, hr⟩ := h
  refine (repRep_parts_nodup hw hr).2.1.filterMap ?_
  intro j j' ρ hj hj'
  simp only [QuerySearch.memberPlace, Option.mem_def, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hj hj'
  obtain ⟨D, -, m, -, rfl⟩ := hj
  obtain ⟨D', -, m', -, he⟩ := hj'
  simp only [Place.mk.injEq, Instance.frame, Ir.Frame.mk.injEq] at he
  exact he.1.1.symm

/-! ## The element -/

/-- No rule of `AStep` applies at an element. -/
theorem aStep_element {w : World} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hel : π.IsElement) (h : AStep w M π rs o) : False := by
  cases h with
  | step _ he => exact he hel
  | keys hx =>
    obtain ⟨k, hk, -⟩ := hel
    rcases hx with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> cases hk
  | _ =>
    obtain ⟨k, hk, -⟩ := hel
    cases hk

theorem aStepOwn_element {w : World} {M : Memo} {π : Place} {rs : List Place} {o : Outcome}
    (hel : π.IsElement) (h : AStepOwn w M π rs o) : False :=
  aStep_element hel (aStepOwn_aStep h)

/-- **`abstract_step` at an element**: the empty result. -/
theorem astep_element_spec {w : World} {ctx : eval.context.Ctx} {heap : eval.heap.Heap}
    {depths : eval.query.table.DepthTable} {limit : Usize} {reps : eval.query.astep.ReadReps}
    {ps : List Place} {place : eval.outcome.Place} {π : Place}
    {more : alloc.vec.Vec eval.outcome.Place}
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    (hD : DepthRep ctx.program.exprs.nodes.val heap depths)
    (hie : eval.query.astep.is_element ctx heap place = ok true) (hel : π.IsElement) :
    eval.query.astep.abstract_step ctx heap depths limit reps place more ⦃ r =>
      AStepFull ctx.program.exprs.nodes.val w ps π heap more r ∧ AStepGrow heap more 0 r ⦄ := by
  rw [abstract_step_element hie]
  refine spec_bind (gathered_new_spec ctx.program.exprs.nodes.val heap) ?_
  intro g hg
  refine spec_bind (gathered_into_result_spec g) ?_
  rintro a ⟨ha1, ha2⟩
  rw [spec_ok]
  refine ⟨⟨⟨heapExtends_refl heap, hw, hcs, hD, fun q hq => by simp at hq, fun res hres => ?_⟩,
    fun q hq => by simp at hq⟩, le_refl _, le_refl _⟩
  simp only [core.result.Result.Ok.injEq] at hres
  subst hres
  refine ⟨rfl, ARep.empty, [], by rw [ha1]; exact hg.1, by rw [ha2]; exact hg.2.1.1,
    List.nodup_nil, Or.inl ⟨fun _ => False, exact_empty, fun _ h => h.elim, ?_, ?_⟩⟩
  · rintro o ⟨M, rs, h, -⟩
    exact (aStep_element hel h).elim
  · intro ρ
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨M, rs, o, h, -⟩
    exact aStepOwn_element hel h

/-! ## The search alone -/

/-- **`abstract_step` at a searched place that is neither a projection nor `and`/`or`**: the
search in the mode of the rule (`search_rule`). The premises are those of `search_rule` but the
mode and the form of the place, which the node gives. -/
theorem astep_search_spec {fam : Expr → Prop} (hSA : StepAt fam) (hGG : StepRefinesGrow.given) (hProj : StepRefinesGrow.project)
    (hNB : StepRefinesGrow.nameBinder)
    {A : Annotations} {LL : Limits}
    {w : World} (H : TS.Hyp w A LL) (hann : w.ctx.ann = A)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {π : Place}
    {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost Lim : Nat} {Ob : List RoomLedger.SObj}
    (hC : CtxRep ctx heap w.ctx) (hWf : WfCtx ctx heap) (hR : w.ctx.Representable)
    (hδ : w.ctx.δ = δRust) (hn : WfExprs ctx.program.exprs.nodes.val) (hcs : CellsSmall heap)
    (hD : DepthRep ctx.program.exprs.nodes.val heap depths)
    (h : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R) (hlimit : limit.val = w.depthLimit)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place π) (hfam : fam π.expr)
    (hfits : ∀ q, π.expr = .number q → Fits q)
    (hx : w.ctx.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u)
    (hk : Searched π.expr) (hnp : ∀ e l ds ty, π.expr ≠ .project e l ds ty)
    (hao : ∀ es, π.expr ≠ .and es ∧ π.expr ≠ .or es)
    (hie : eval.query.astep.is_element ctx heap place = ok false) (hel : ¬ π.IsElement)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ ps, GoodP w A ρ) (hgπ : GoodP w A π)
    (hsuf : Sufficient w R π) (hps : PartSufficient w R ps π)
    (hRF : TS.RowsFixed w)
    (hcost : ∀ fs, Reach (SK w.ctx R ps (modeOf π.expr) π) fs →
      TS.SideCost w.ctx (Memo.ofEntries (nodeEntries [] fs)) π)
    (pay : NodePayment w R ps π Cost Ob ∨ NodeOk (searchEnv ctx heap w R ps π Cr Cost Ob) ctx place Lim)
    (hCr : ∀ fs rs o, Reach (SK w.ctx R ps (modeOf π.expr) π) fs →
      SK w.ctx R ps (modeOf π.expr) π fs = .leaf (.done rs o) → rs.dedup.length ≤ Cr)
    (hroom : LoopRoom (searchEnv ctx heap w R ps π Cr Cost Ob) Lim rr)
    (hLim : Lim + 2 ^ 45 ≤ Usize.max)
    (hmore : more.val.length + (searchEnv ctx heap w R ps π Cr Cost Ob).T ≤ Usize.max) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepFull ctx.program.exprs.nodes.val w ps π heap more r ∧
      AStepGrowS ctx.program.exprs.nodes.val Ob heap more
        ((searchEnv ctx heap w R ps π Cr Cost Ob).T * (Cost + 5)) r ⦄ := by
  obtain ⟨n, mode, hnode, hs, hmode⟩ := searchNode_of_expr hp.2 hk hnp hao
  rw [abstract_step_search hie hnode hs]
  unfold searchRule
  simp only [lift, bind_ok]
  refine spec_bind (search_rule hSA hGG hProj hNB H hann hC hWf hR hδ hn hcs hD h hlimit hp hfam hfits hx hk
    hnp hel hmode hA hg hgπ hsuf hps hRF hcost pay hCr hroom hLim hmore) ?_
  rintro ⟨res, heap1, depths1, more1⟩ ⟨hpost, hok⟩
  have hfull := searchEnv_errPost H hRF hk hel hA hg hgπ hpost
  obtain ⟨hx1, hw1, hcs1, hD1, hcells, hrest⟩ := hpost
  have hT : (searchEnv ctx heap w R ps π Cr Cost Ob).T ≤
      (searchEnv ctx heap w R ps π Cr Cost Ob).T * (Cost + 5) := Nat.le_mul_of_pos_right _ (by omega)
  cases res with
  | Err q =>
    simp only [Std.uncurry_apply_pair]
    rw [QueryWorld.branch_err', bind_ok]
    dsimp only
    rw [QueryWorld.from_residual_err', bind_ok, spec_ok]
    obtain ⟨-, -, tl, -, -, -, hm, -, htl⟩ := id hrest
    refine ⟨⟨⟨hx1, hw1, hcs1, hD1, fun q' hq' => by cases hq'; exact astepErr_of_search hrest,
      fun r hr => by cases hr⟩, fun q' hq' => by cases hq'; exact hfull q rfl⟩, hcells, ?_⟩
    show more1.val.length ≤ _
    rw [hm, List.length_append]
    omega
  | Ok g =>
    simp only [Std.uncurry_apply_pair]
    rw [QueryWorld.branch_ok', bind_ok]
    dsimp only
    obtain ⟨sv, rds, hg1, hex1, hmay, hout, hrd, -⟩ := hok g rfl
    obtain ⟨hm1, -⟩ := hrest
    refine spec_bind (gathered_into_result_spec g) ?_
    rintro a ⟨ha1, ha2⟩
    rw [spec_ok]
    refine ⟨⟨⟨hx1, hw1, hcs1, hD1, fun q hq => by simp at hq, fun r hr => ?_⟩,
      fun q hq => by simp at hq⟩, hcells, by show more1.val.length ≤ _; rw [hm1]; omega⟩
    simp only [core.result.Result.Ok.injEq] at hr
    subst hr
    refine ⟨by rw [hm1], sv, rds, by rw [ha1]; exact hg1.1, by rw [ha2]; exact hg1.2.1.1,
      hg1.2.1.2.1, Or.inl ⟨_, hex1, hmay, hout, hrd⟩⟩

/-! ## The projection -/

/-- **`abstract_step` at a projection** (`project_rule`). -/
theorem astep_project_spec {fam : Expr → Prop} (hSA : StepAt fam) (hGG : StepRefinesGrow.given) (hProj : StepRefinesGrow.project)
    (hNB : StepRefinesGrow.nameBinder)
    {A : Annotations} {LL : Limits}
    {w : World} (H : TS.Hyp w A LL) (hann : w.ctx.ann = A)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable}
    {limit : Usize} {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {Φ : Ir.Frame} {e : Expr} {lab : Nat} {ds : Finset Nat} {ty : Ty}
    {more : alloc.vec.Vec eval.outcome.Place} {Cr Cost Lim : Nat}
    (hC : CtxRep ctx heap w.ctx) (hWf : WfCtx ctx heap) (hR : w.ctx.Representable)
    (hδ : w.ctx.δ = δRust) (hn : WfExprs ctx.program.exprs.nodes.val) (hcs : CellsSmall heap)
    (hD : DepthRep ctx.program.exprs.nodes.val heap depths)
    (h : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R) (hlimit : limit.val = w.depthLimit)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, .project e lab ds ty⟩)
    (hfam : fam (.project e lab ds ty)) (hx : w.ctx.prog.HasExpr (.project e lab ds ty))
    (hie : eval.query.astep.is_element ctx heap place = ok false)
    (hel : ¬ Place.IsElement ⟨Φ, .project e lab ds ty⟩)
    (hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)) (hg : ∀ ρ ∈ ps, GoodP w A ρ)
    (hgπ : GoodP w A ⟨Φ, .project e lab ds ty⟩)
    (hsuf : Sufficient w R ⟨Φ, .project e lab ds ty⟩)
    (hps : PartSufficient w R ps ⟨Φ, .project e lab ds ty⟩) (hRF : TS.RowsFixed w)
    (hcost : ∀ fs, Reach (SK w.ctx R ps .pass ⟨Φ, .project e lab ds ty⟩) fs →
      TS.SideCost w.ctx (Memo.ofEntries (nodeEntries [] fs)) ⟨Φ, .project e lab ds ty⟩)
    (hCost : ∀ fs rs o, Reach (SK w.ctx R ps .pass ⟨Φ, .project e lab ds ty⟩) fs →
      stepRes w.ctx ⟨Φ, .project e lab ds ty⟩ (nodeEntries [] fs) = .done rs o →
      searchStepCost ⟨Φ, .project e lab ds ty⟩ (16 + 4 * max rs.dedup.length o.listLen + shapeCost ⟨Φ, .project e lab ds ty⟩) ≤ Cost)
    (hCostN : NeedCost ⟨Φ, .project e lab ds ty⟩ Cost)
    (hCr : ∀ fs rs o, Reach (SK w.ctx R ps .pass ⟨Φ, .project e lab ds ty⟩) fs →
      SK w.ctx R ps .pass ⟨Φ, .project e lab ds ty⟩ fs = .leaf (.done rs o) → rs.dedup.length ≤ Cr)
    (hroom : LoopRoom (searchEnv ctx heap w R ps ⟨Φ, .project e lab ds ty⟩ Cr Cost) Lim rr)
    (hLim : Lim + 2 ^ 45 ≤ Usize.max)
    (hmore : more.val.length + (searchEnv ctx heap w R ps ⟨Φ, .project e lab ds ty⟩ Cr Cost).T ≤
      Usize.max)
    (hpg : ProgramRep ctx.program w.ctx.prog)
    (hT : TablesRep ctx.program ctx.annotations ctx.tables)
    (hI : Lemma.Machine.GvInternAt ctx.program.exprs.nodes.val)
    (hmem : ∀ j, MayOut w ⟨Φ, e⟩ (.val (.inst j)) → ∃ ρ, memberPlace w.ctx.prog lab j = some ρ)
    (hroomH : ⟨Φ, e⟩ ∈ ps → 6 * (heap.cells.val.length +
      (searchEnv ctx heap w R ps ⟨Φ, .project e lab ds ty⟩ Cr Cost).T * (Cost + 5) +
        (R ⟨Φ, e⟩).rep.parts.insts.length) + ps.length + 4 ≤ Usize.max)
    (hroomm : ⟨Φ, e⟩ ∈ ps → more.val.length + (R ⟨Φ, e⟩).rep.parts.insts.length ≤ Usize.max) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepFull ctx.program.exprs.nodes.val w ps ⟨Φ, .project e lab ds ty⟩ heap more r ∧
      AStepGrow heap more ((searchEnv ctx heap w R ps ⟨Φ, .project e lab ds ty⟩ Cr Cost).T * (Cost + 5) +
        opInsts ps R ⟨Φ, e⟩) r ∧
      (∀ q, r.1 = .Err q → ¬ ProjectDone w ps R Φ e lab ⟨Φ, .project e lab ds ty⟩) ∧
      (∀ res, r.1 = .Ok res → ProjectDone w ps R Φ e lab ⟨Φ, .project e lab ds ty⟩) ⦄ := by
  obtain ⟨j, u, dsv, t, hnode⟩ : ∃ j u dsv t,
      ctx.program.exprs.nodes.val[place.expr.val]? = some (.Project j u dsv t) := by
    have := hp.2
    cases this with
    | project h => exact ⟨_, _, _, _, h⟩
  rw [abstract_step_project hie hnode]
  refine spec_mono (project_rule hSA hGG hProj hNB H hann hC hWf hR hδ hn hcs hD h hlimit hp hfam hx hel hA hg
    hgπ hsuf hps hRF hcost hCost hCostN hCr hroom hLim hmore hpg hT hI hmem hroomH hroomm) ?_
  rintro ⟨res, heap1, depths1, more1⟩ ⟨⟨hx1, hw1, hcs1, hD1, herr, hok⟩, hcl, hmo, hdet⟩
  refine ⟨⟨⟨hx1, hw1, hcs1, hD1, fun q hq => ?_, fun r hr => ?_⟩,
    fun q hq => projectErr_errPost H hRF hel hA hg hgπ (herr q hq)⟩, ⟨hcl, hmo⟩, hdet⟩
  · rcases herr q hq with hs | ⟨hin, hq', hm⟩ | ⟨hin, miss, hmiss, hhd, hm⟩
    · obtain ⟨-, -, -, -, -, hrest⟩ := hs
      exact astepErr_of_search hrest
    · exact ⟨_, [], [], hq', hin, by rw [hm]; simp, .nil, (fun _ h => by cases h),
        List.nodup_singleton _⟩
    · have hFn : ((memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep).filter fun π => π ∉ ps).Nodup :=
        List.Nodup.filter _ (memberPlaces_nodup hWf.2.2.1 (repRep_of_mem h hin))
      generalize hF : ((memberPlaces w.ctx.prog lab (R ⟨Φ, e⟩).rep).filter fun π => π ∉ ps) = F
        at hmiss hFn
      have hnot : ∀ x ∈ F, x ∉ ps := fun x hx => by
        rw [← hF] at hx
        simpa using (List.mem_filter.mp hx).2
      cases hmiss with
      | nil => cases hhd
      | @cons q' σ tl σs' hq1 htl =>
        cases hhd
        exact ⟨σ, tl, σs', hq1, hnot σ List.mem_cons_self, by simpa using hm, htl,
          fun σ' h' => hnot σ' (List.mem_cons_of_mem _ h'), hFn⟩
  · obtain ⟨hm, C, rds, hC, hex, hmay, hout, hrds, hnd, hrd, -⟩ := hok r hr
    exact ⟨hm, C, rds, hC, hrds, hnd, Or.inl ⟨_, hex, hmay, hout, hrd⟩⟩

end Lemma.Link.QueryAStep
