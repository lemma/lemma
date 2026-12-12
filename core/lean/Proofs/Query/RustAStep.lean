module

public import Proofs.Steps.GrowS1
public import Proofs.Query.RustAStepFold
public import Proofs.Query.RustAStepJunction
public import Proofs.Query.RustAStepBody
public import Proofs.Query.RustAStepEnd
public import Proofs.Query.RustAStepKeyed
public import Proofs.Query.RustWorldRulesPick
public import Proofs.StepRefinesAll
public import Proofs.Steps.GrowGivenFinal

/-! Part C7c of goal 5: **the whole `abstract_step`** (`astep.rs`), by cases on the node, from the
rules of C7a, C7b and C8. `is_element` (C9b's `is_element_spec`) splits the elements off; at any
other place the node picks the rule.

The facts the world has for every rule are `AStepEnv` (with `QWorld`, which gives `Sufficient`,
`PartSufficient`, `RowsFixed`, `FamilyUnobserved` and `pinned_unique`). `StepAt` is
`stepAny stepRefines`. What a rule needs beyond them (the costs, the rooms, the loop environment
of the search) is its premise in `RulePrem`, by the expression at the place. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.QueryAStep

open Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryTable Lemma.Ir Lemma.Ir.AbsStep
open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.RecordJoin
open Lemma.Link.QuerySearch Lemma.Link.QueryLists
open Classical

/-- `StepAt` at every expression. -/
theorem stepAtAll : StepAt (fun _ => True) :=
  Lemma.Machine.stepAny Lemma.Proofs.stepRefines

/-- **The facts of the world of a query that every rule of `abstract_step` uses**: the world,
the reps of the context, the heap and the table of depths, and the sets `R` given at the places
`ps`, each exact and good. -/
structure AStepEnv (w : World) (A : Annotations) (LL : Limits) (ctx : eval.context.Ctx)
    (heap : eval.heap.Heap) (depths : eval.query.table.DepthTable) (limit : Usize)
    (rr : eval.query.astep.ReadReps) (ps : List Place) (R : Place → ARec) : Prop where
  hW : QWorld w A
  H : TS.Hyp w A LL
  hann : w.ctx.ann = A
  hC : CtxRep ctx heap w.ctx
  hWf : WfCtx ctx heap
  hR : w.ctx.Representable
  hδ : w.ctx.δ = δRust
  hn : WfExprs ctx.program.exprs.nodes.val
  hw : WfHeap ctx.program.exprs.nodes.val heap
  hcs : CellsSmall heap
  hroomC : heap.cells.val.length < Usize.max
  hD : DepthRep ctx.program.exprs.nodes.val heap depths
  hrr : ReadRepsRep ctx.program.exprs.nodes.val heap rr ps R
  hlimit : limit.val = w.depthLimit
  hA : ∀ ρ ∈ ps, ARec.Rep w ρ (R ρ)
  hg : ∀ ρ ∈ ps, GoodP w A ρ
  hsz : ∀ ρ ∈ ps, (R ρ).rep.size + 2 ≤ Usize.max

/-- The premises of `search_rule` (C7a) beyond `AStepEnv`: the costs, the objects `Ob` of the
loop (sl-run-18: they hold the objects of a `given` at every node, and `Cost` has no
`suppliedCost`) and the rooms. -/
structure SearchRest (w : World) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (rr : eval.query.astep.ReadReps) (ps : List Place) (R : Place → ARec) (π : Place)
    (more : alloc.vec.Vec eval.outcome.Place) (Cr Cost Lim : Nat) (Ob : List RoomLedger.SObj) :
    Prop where
  hfits : ∀ q, π.expr = .number q → Fits q
  hx : w.ctx.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u
  hcost : ∀ fs, Reach (SK w.ctx R ps (modeOf π.expr) π) fs →
    TS.SideCost w.ctx (Memo.ofEntries (nodeEntries [] fs)) π
  hCost : (∀ l fb, π.expr ≠ .given l fb) → ∀ fs rs o,
    Reach (SK w.ctx R ps (modeOf π.expr) π) fs →
      stepRes w.ctx π (nodeEntries [] fs) = .done rs o →
    searchStepCost π (16 + 4 * max rs.dedup.length o.listLen + shapeCost π) ≤ Cost
  hCostN : NeedCost π Cost
  hOb : ∀ fs, Reach (SK w.ctx R ps (modeOf π.expr) π) fs →
    ∀ x ∈ GrowObjs.given w.ctx (Memo.ofEntries (nodeEntries [] fs)) π, x ∈ Ob
  hCr : ∀ fs rs o, Reach (SK w.ctx R ps (modeOf π.expr) π) fs →
    SK w.ctx R ps (modeOf π.expr) π fs = .leaf (.done rs o) → rs.dedup.length ≤ Cr
  hroom : LoopRoom (searchEnv ctx heap w R ps π Cr Cost Ob) Lim rr
  hLim : Lim + 2 ^ 45 ≤ Usize.max
  hmore : more.val.length + (searchEnv ctx heap w R ps π Cr Cost Ob).T ≤ Usize.max

/-- The premises of `project_rule` (C7a) beyond `AStepEnv`. -/
structure ProjectRest (w : World) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (rr : eval.query.astep.ReadReps) (ps : List Place) (R : Place → ARec) (Φ : Ir.Frame)
    (e : Expr) (lab : Nat) (ds : Finset Nat) (ty : Ty) (more : alloc.vec.Vec eval.outcome.Place)
    (Cr Cost Lim : Nat) : Prop where
  hx : w.ctx.prog.HasExpr (.project e lab ds ty)
  hcost : ∀ fs, Reach (SK w.ctx R ps .pass ⟨Φ, .project e lab ds ty⟩) fs →
    TS.SideCost w.ctx (Memo.ofEntries (nodeEntries [] fs)) ⟨Φ, .project e lab ds ty⟩
  hCost : ∀ fs rs o, Reach (SK w.ctx R ps .pass ⟨Φ, .project e lab ds ty⟩) fs →
      stepRes w.ctx ⟨Φ, .project e lab ds ty⟩ (nodeEntries [] fs) = .done rs o →
    searchStepCost ⟨Φ, .project e lab ds ty⟩ (16 + 4 * max rs.dedup.length o.listLen + shapeCost ⟨Φ, .project e lab ds ty⟩) ≤ Cost
  hCostN : NeedCost ⟨Φ, .project e lab ds ty⟩ Cost
  hCr : ∀ fs rs o, Reach (SK w.ctx R ps .pass ⟨Φ, .project e lab ds ty⟩) fs →
    SK w.ctx R ps .pass ⟨Φ, .project e lab ds ty⟩ fs = .leaf (.done rs o) → rs.dedup.length ≤ Cr
  hroom : LoopRoom (searchEnv ctx heap w R ps ⟨Φ, .project e lab ds ty⟩ Cr Cost) Lim rr
  hLim : Lim + 2 ^ 45 ≤ Usize.max
  hmore : more.val.length + (searchEnv ctx heap w R ps ⟨Φ, .project e lab ds ty⟩ Cr Cost).T ≤
    Usize.max
  hpg : ProgramRep ctx.program w.ctx.prog
  hT : TablesRep ctx.program ctx.annotations ctx.tables
  hI : Lemma.Machine.GvInternAt ctx.program.exprs.nodes.val
  hmem : ∀ j, MayOut w ⟨Φ, e⟩ (.val (.inst j)) → ∃ ρ, memberPlace w.ctx.prog lab j = some ρ
  hroomH : ⟨Φ, e⟩ ∈ ps → 6 * (heap.cells.val.length +
    (searchEnv ctx heap w R ps ⟨Φ, .project e lab ds ty⟩ Cr Cost).T * (Cost + 5) +
      (R ⟨Φ, e⟩).rep.parts.insts.length) + ps.length + 4 ≤ Usize.max
  hroomm : ⟨Φ, e⟩ ∈ ps → more.val.length + (R ⟨Φ, e⟩).rep.parts.insts.length ≤ Usize.max

/-- The premises of `strict_fold_rule` (C7a) beyond `AStepEnv`: the operands, the costs and the
rooms. -/
structure FoldRest (w : World) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (rr : eval.query.astep.ReadReps) (ps : List Place) (R : Place → ARec) (π : Place)
    (πs : List Place) (Cost Lim : Nat) : Prop where
  hfo : foldOperands w.ctx π = some πs
  hsz : ∀ m u, π.expr = .sizeOf m u → π.frame = π.frame.instance.sizeFrame
  hfits : ∀ q, π.expr = .number q → Fits q
  hx : w.ctx.prog.HasExpr π.expr ∨ ∃ m u, π.expr = .sizeOf m u
  hcost : ∀ fs, Reach (SK w.ctx R ps .values π) fs →
    TS.SideCost w.ctx (Memo.ofEntries (nodeEntries [] fs)) π
  hCost : ∀ fs rs o, Reach (SK w.ctx R ps .values π) fs →
      stepRes w.ctx π (nodeEntries [] fs) = .done rs o →
    16 + 4 * max rs.dedup.length o.listLen + suppliedCost w.ctx π + shapeCost π ≤ Cost
  hCostN : 16 + suppliedCost w.ctx π + shapeCost π ≤ Cost
  hroomL : FoldGate R π πs → LoopRoom (foldEnv ctx heap w R ps π πs Cost) Lim rr
  hLim : Lim + 2 ^ 45 ≤ Usize.max
  hroom : πs.dedup.length + 2 ≤ Usize.max

/-- The rooms of `andOr_junction_spec` (C7b). -/
structure JunctionRest (heap : eval.heap.Heap) (Φ : Ir.Frame) (es : List Expr) : Prop where
  hroomE : es.length + 2 ≤ Usize.max
  hroomH : heap.cells.val.length + (andOrPlaces Φ es).length + 3 ≤ Usize.max
  hroomR : (andOrPlaces Φ es).length + 3 ≤ Usize.max

/-- The premises of `body_operator_spec` (C7b) beyond `AStepEnv`, for the list node `lI`. -/
structure BodyRest (w : World) (A : Annotations) (LL : Limits) (ctx : eval.context.Ctx)
    (heap : eval.heap.Heap) (limit : Usize) (rr : eval.query.astep.ReadReps)
    (ps : List Place) (R : Place → ARec) (place : eval.outcome.Place) (lI : Usize)
    (Φ : Ir.Frame) (x l e : Expr) (more : alloc.vec.Vec eval.outcome.Place)
    (Lm : LoopEnv) (Lim Hb Sz : Nat) : Prop where
  hE : RaiseEnv ctx w.ctx
  hroom : Lists.ListRoom heap
  hMap : x = .map l e → MapPrem Lm Lim { ctx, reps := rr, limit } place w A LL
    ctx.program.exprs.nodes.val heap ps R ⟨Φ, x⟩ more Hb Sz
  hEw : EwX x l e → ∀ (vI : Usize) v ts, ValueRep ctx.program.exprs.nodes.val heap vI.val v →
    v.asList? = some ts → (∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) →
    EwPrem w A LL (atOf ctx { ctx, reps := rr, limit } place lI) ctx.program.exprs.nodes.val heap
      ps R Φ x l e vI v ts more Hb Sz
  hFz : x = .find l e → 6 * (heap.cells.val.length + Hb) + 2 ≤ Usize.max ∧
    3 * (heap.cells.val.length + Hb) ≤ Sz
  hHb : ListBody x l e → ∀ v ts, (∀ o, MayOut w ⟨Φ, l⟩ o ↔ o = .val v) → v.asList? = some ts →
    4 * ts.length + 3 ≤ Hb
  hSz : Sz + 2 ≤ Usize.max

/-- The premises of `end_spec` (C7b) beyond `AStepEnv`: the search in the mode `Pass` as
`LoopHyp` over the heap, the places and the sets given, with no objects (`Ob`), and the rooms. -/
structure EndRest (w : World) (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (limit : Usize)
    (rr : eval.query.astep.ReadReps) (ps : List Place) (R : Place → ARec)
    (place : eval.outcome.Place) (Φ : Ir.Frame) (first : Bool) (l : Expr)
    (more : alloc.vec.Vec eval.outcome.Place) (L : LoopEnv) (Lim : Nat) : Prop where
  hL0 : L.heap0 = heap
  hLp : L.ps = ps
  hLR : L.R = R
  H : LoopHyp L Lim ctx.program ctx.annotations ctx.tables ctx.request place .Pass rr limit
  hfR0 : L.fixedR = []
  hfx : L.fixedL = []
  hOb : L.Ob = []
  hmore : more.val.length + L.T ≤ Usize.max
  hc : L.c = w.ctx
  hS : L.S = stepRes L.c ⟨Φ, endX first l⟩
  hlim : L.lim = w.depthLimit
  hroom : (⟨Φ, l⟩ : Place) ∈ L.ps → 6 * (L.heap0.cells.val.length + L.T * (L.Cost + 5) +
    2 * (repLists (L.R ⟨Φ, l⟩).rep).length) + L.ps.length + 4 ≤ Usize.max

/-- **The premise of the rule of `abstract_step` at `⟨Φ, x⟩`**, by the expression `x`. -/
def RulePrem (w : World) (A : Annotations) (LL : Limits) (ctx : eval.context.Ctx)
    (heap : eval.heap.Heap) (depths : eval.query.table.DepthTable) (limit : Usize)
    (rr : eval.query.astep.ReadReps) (ps : List Place) (R : Place → ARec)
    (place : eval.outcome.Place) (Φ : Ir.Frame) (x : Expr)
    (more : alloc.vec.Vec eval.outcome.Place) : Prop :=
  match x with
  | .project e lab ds ty => ∃ Cr Cost Lim, ProjectRest w ctx heap rr ps R Φ e lab ds ty more Cr Cost Lim
  | .prim .. | .violate .. | .range .. | .member .. | .lower .. | .upper .. | .sizeOf .. =>
    ∃ πs Cost Lim, FoldRest w ctx heap rr ps R ⟨Φ, x⟩ πs Cost Lim
  | .and es | .or es => JunctionRest heap Φ es
  | .map l e | .filter l e | .sort l e _ | .find l e | .any l e | .all l e | .sum l e _
  | .product l e => ∀ lI : Usize, ExprRep ctx.program.exprs.nodes.val lI.val l →
    ∃ Lm Lim Hb Sz, BodyRest w A LL ctx heap limit rr ps R place lI Φ x l e more Lm Lim Hb Sz
  | .first l => ∃ L Lim, EndRest w ctx heap limit rr ps R place Φ true l more L Lim
  | .last l => ∃ L Lim, EndRest w ctx heap limit rr ps R place Φ false l more L Lim
  | .unique l | .index l => ∀ lI : Usize, ExprRep ctx.program.exprs.nodes.val lI.val l →
    KeyedPost ctx heap depths limit rr place lI more w ps ⟨Φ, x⟩ ∧
      KeyedErrPost ctx heap limit rr place lI more w ⟨Φ, x⟩
  | .lookup .. => LookupPost ctx heap depths limit rr place more w ps ⟨Φ, x⟩ ∧
    LookupErrPost ctx heap depths limit rr place more w ⟨Φ, x⟩
  | _ => ∃ Cr Cost Lim Ob, SearchRest w ctx heap rr ps R ⟨Φ, x⟩ more Cr Cost Lim Ob

theorem disp_search {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {π : Place} {more : alloc.vec.Vec eval.outcome.Place}
    (E : AStepEnv w A LL ctx heap depths limit rr ps R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place π) (hgπ : GoodP w A π)
    (hk : Searched π.expr) (hnp : ∀ e l ds ty, π.expr ≠ .project e l ds ty)
    (hao : ∀ es, π.expr ≠ .and es ∧ π.expr ≠ .or es)
    (hie : eval.query.astep.is_element ctx heap place = ok false) (hel : ¬ π.IsElement)
    (B : ∃ Cr Cost Lim Ob, SearchRest w ctx heap rr ps R π more Cr Cost Lim Ob) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepFull ctx.program.exprs.nodes.val w ps π heap more r ⦄ := by
  obtain ⟨Cr, Cost, Lim, Ob, B⟩ := B
  exact spec_mono (astep_search_spec stepAtAll StepRefinesGrow.given_proof stepGrow_project stepGrow_nameBinder E.H E.hann E.hC E.hWf
    E.hR E.hδ E.hn E.hcs E.hD E.hrr E.hlimit hp trivial B.hfits B.hx hk hnp hao hie hel E.hA E.hg hgπ
    (qWorld_sufficient E.hW R hk) (qWorld_partSufficient E.hW R ps hk) (qWorld_rowsFixed E.hW)
    B.hcost (.inl ⟨B.hCost,B.hCostN,B.hOb⟩) B.hCr B.hroom B.hLim B.hmore) fun _ h => h.1

theorem disp_fold {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {π : Place} {more : alloc.vec.Vec eval.outcome.Place}
    (E : AStepEnv w A LL ctx heap depths limit rr ps R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place π) (hgπ : GoodP w A π)
    (hie : eval.query.astep.is_element ctx heap place = ok false)
    (B : ∃ πs Cost Lim, FoldRest w ctx heap rr ps R π πs Cost Lim) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepFull ctx.program.exprs.nodes.val w ps π heap more r ⦄ := by
  obtain ⟨πs, Cost, Lim, B⟩ := B
  refine spec_mono (astep_fold_spec (hSA := stepAtAll)
    { hH := E.H, hann := E.hann, hC := E.hC, hWf := E.hWf, hR := E.hR, hδ := E.hδ, hn := E.hn,
      hcs := E.hcs, hD := E.hD, hreps := E.hrr, hlimit := E.hlimit, hfo := B.hfo, hsz := B.hsz,
      hp := hp, hfam := trivial, hfits := B.hfits, hx := B.hx, hA := E.hA, hg := E.hg,
      hgπ := hgπ, hRF := qWorld_rowsFixed E.hW, hcost := B.hcost, hCost := B.hCost,
      hCostN := B.hCostN, hroomL := B.hroomL, hLim := B.hLim, hroom := B.hroom } hie more)
    fun _ h => h.1

theorem disp_body {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {Φ : Ir.Frame} {x l e : Expr} {lI : Usize}
    {n : ir.program.Node} {more : alloc.vec.Vec eval.outcome.Place}
    (E : AStepEnv w A LL ctx heap depths limit rr ps R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩)
    (hie : eval.query.astep.is_element ctx heap place = ok false)
    (hb : x.bodyOp? = some (l, e))
    (hnode : ctx.program.exprs.nodes.val[place.expr.val]? = some n) (hs : bodyNode n = some lI)
    (hl : ExprRep ctx.program.exprs.nodes.val lI.val l)
    (B : ∃ Lm Lim Hb Sz, BodyRest w A LL ctx heap limit rr ps R place lI Φ x l e more Lm Lim Hb Sz) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepFull ctx.program.exprs.nodes.val w ps ⟨Φ, x⟩ heap more r ⦄ := by
  obtain ⟨Lm, Lim, Hb, Sz, B⟩ := B
  exact spec_mono (astep_body_spec Lm Lim E.hW E.hg hie E.hn E.hw E.hcs B.hroom E.hD B.hE E.hrr E.hA E.hsz
    hp.1 hp.2 hl hb ⟨n, hnode, hs⟩ B.hMap B.hEw B.hFz B.hHb B.hSz) fun _ h => h.1

theorem disp_end {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {Φ : Ir.Frame} {first : Bool} {l : Expr}
    {more : alloc.vec.Vec eval.outcome.Place}
    (E : AStepEnv w A LL ctx heap depths limit rr ps R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, endX first l⟩)
    (hgπ : GoodP w A ⟨Φ, endX first l⟩)
    (hie : eval.query.astep.is_element ctx heap place = ok false)
    (B : ∃ L Lim, EndRest w ctx heap limit rr ps R place Φ first l more L Lim) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepFull ctx.program.exprs.nodes.val w ps ⟨Φ, endX first l⟩ heap more r ⦄ := by
  obtain ⟨L, Lim, B⟩ := B
  have hN : ctx.program.exprs.nodes.val = L.nodes := B.H.nodes
  obtain ⟨hL0, hLp, hLR⟩ := And.intro B.hL0 (And.intro B.hLp B.hLR)
  subst hL0 hLp hLR
  have hw := E.hw
  have hD := E.hD
  rw [hN] at hp hw hD ⊢
  exact spec_mono (astep_end_spec B.H E.hW hie depths more B.hfR0 B.hfx B.hOb hw E.hcs hD B.hmore B.hc B.hS
    B.hlim E.hA E.H E.hg hgπ hp.1 hp.2 E.hsz B.hroom) fun _ h => h.1

/-- **`abstract_step`** at the place `⟨Φ, x⟩`: the post `AStepPost` and the post of its error
`AStepErrPost` (`AStepFull`), from the facts of the world
(`AStepEnv`), the place good, and, at a place that is not an element, the premise of its rule
(`RulePrem`). -/
theorem abstract_step_spec {w : World} {A : Annotations} {LL : Limits} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {depths : eval.query.table.DepthTable} {limit : Usize}
    {rr : eval.query.astep.ReadReps} {ps : List Place} {R : Place → ARec}
    {place : eval.outcome.Place} {Φ : Ir.Frame} {x : Expr}
    {more : alloc.vec.Vec eval.outcome.Place}
    (E : AStepEnv w A LL ctx heap depths limit rr ps R)
    (hp : PlaceRep ctx.program.exprs.nodes.val heap place ⟨Φ, x⟩) (hgπ : GoodP w A ⟨Φ, x⟩)
    (hP : ¬ Place.IsElement ⟨Φ, x⟩ → RulePrem w A LL ctx heap depths limit rr ps R place Φ x more) :
    eval.query.astep.abstract_step ctx heap depths limit rr place more ⦃ r =>
      AStepFull ctx.program.exprs.nodes.val w ps ⟨Φ, x⟩ heap more r ⦄ := by
  obtain ⟨b, hb, hbe⟩ := s1_spec_exists (QueryWorld.is_element_spec rfl E.hw E.hroomC hp)
  by_cases hel : Place.IsElement ⟨Φ, x⟩
  · obtain rfl : b = true := hbe.2 hel
    exact spec_mono (astep_element_spec E.hw E.hcs E.hD hb hel) fun _ h => h.1
  · obtain rfl : b = false := by
      cases b
      · rfl
      · exact absurd (hbe.1 rfl) hel
    have P := hP hel
    have hx := hp.2
    generalize hi : place.expr.val = i at hx
    have nd : ∀ {n}, ctx.program.exprs.nodes.val[i]? = some n →
        ctx.program.exprs.nodes.val[place.expr.val]? = some n := fun h => by rw [hi]; exact h
    cases hx with
    | boolean | number | text | givenNone | givenSome | «self» | «name» | binder | apply | unit
    | choose | list | append | top =>
      exact disp_search E hp hgπ trivial (fun _ _ _ _ h => by cases h)
        (fun _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩) hb hel P
    | project h =>
      obtain ⟨Cr, Cost, Lim, B⟩ := P
      refine spec_mono (astep_project_spec stepAtAll StepRefinesGrow.given_proof stepGrow_project stepGrow_nameBinder E.H E.hann E.hC E.hWf E.hR E.hδ E.hn E.hcs E.hD E.hrr
        E.hlimit hp trivial B.hx hb hel E.hA E.hg hgπ (qWorld_sufficient E.hW R (π := ⟨Φ, .project _ _ _ _⟩) trivial)
        (qWorld_partSufficient E.hW R ps (π := ⟨Φ, .project _ _ _ _⟩) trivial) (qWorld_rowsFixed E.hW) B.hcost B.hCost
        B.hCostN B.hCr B.hroom B.hLim B.hmore B.hpg B.hT B.hI B.hmem B.hroomH B.hroomm)
        fun _ h => h.1
    | prim | range | lower | upper | member | violate | sizeOf => exact disp_fold E hp hgπ hb P
    | and h =>
      exact spec_mono (astep_andOr_spec E.hn E.hw E.hcs E.hD E.hrr E.hA E.hsz
        (Or.inl ⟨rfl, rfl⟩) hp hb P.hroomE P.hroomH P.hroomR more) fun _ h => h.1
    | or h =>
      exact spec_mono (astep_andOr_spec E.hn E.hw E.hcs E.hD E.hrr E.hA E.hsz
        (Or.inr ⟨rfl, rfl⟩) hp hb P.hroomE P.hroomH P.hroomR more) fun _ h => h.1
    | map h hl => exact disp_body E hp hb rfl (nd h) rfl hl (P _ hl)
    | filter h hl => exact disp_body E hp hb rfl (nd h) rfl hl (P _ hl)
    | sort h hl => exact disp_body E hp hb rfl (nd h) rfl hl (P _ hl)
    | find h hl => exact disp_body E hp hb rfl (nd h) rfl hl (P _ hl)
    | any h hl => exact disp_body E hp hb rfl (nd h) rfl hl (P _ hl)
    | all h hl => exact disp_body E hp hb rfl (nd h) rfl hl (P _ hl)
    | sum h hl => exact disp_body E hp hb rfl (nd h) rfl hl (P _ hl)
    | product h hl => exact disp_body E hp hb rfl (nd h) rfl hl (P _ hl)
    | first h => exact disp_end (first := true) E hp hgπ hb P
    | last h => exact disp_end (first := false) E hp hgπ hb P
    | unique h hl => exact astep_keyed_spec hb (nd h) rfl (P _ hl).1 (P _ hl).2
    | index h hl => exact astep_keyed_spec hb (nd h) rfl (P _ hl).1 (P _ hl).2
    | lookup h => exact astep_lookup_spec hb (nd h) P.1 P.2

end Lemma.Link.QueryAStep
