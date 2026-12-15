module
public import Proofs.Query.QueryRun
public import Proofs.Query.RustWorldEnsure10
public import Proofs.Query.RustWorldGlobalRecallR
public import Proofs.Query.RustKids
public import Proofs.Query.RustAStepSpec
public import Proofs.QueryDemandReached
public import Proofs.QueryDemandEntry
public import Proofs.QueryFamilyBase
public import Proofs.QueryRank
public import Proofs.Machine.Top
public import Proofs.Query.RustCloseClosedL
public import Proofs.Query.RoomLedgerEnsureAt
public import Proofs.Query.RoomLedgerClassWalk
public import Proofs.Query.RoomLedgerWildF
public import Proofs.Query.RoomLedgerUniv

/-! Part C11 of goal 5: **`close` at the place of an entry of an answer of `total`**, in the world of
`query` (`c.widening A L`), in the ledger (rd-run-20), with every world premise of `close_closedL`
discharged but those of the ledger (`close_entry`): `Demand.Env` (`env_widening`), the context
(`CtxAgree`, `WCtx`, `SiteSpec` from the program the context stands for), the run
(`run_goodMet`, `askOk_query'`), `ensure` (`ensure_asked_L`), the entry (`answer_good_widening`,
`entry_region_widening`, `entry_noZ`, `entry_rootless`, `tab_entry`). Left: the premises of the
ledger of the run (`RunLedger`: the universe fits, the additive abstract step, the walks, the
covers of the runs), `KeyFit`, `World::global_reads` in the ledger (`GlobLedgerRun`), the keys a visit
interns covered (`PlaceCover`, `RouteCover`), the world before in the ledger (`MWorldL`) and the
rooms of the vectors of the machine (`CloseRoomL`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryTop

open Lemma.Link Lemma.Link.RoomLedger Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Link.QueryTable Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Link.QueryClose Lemma.Ir.FramesSitedProof

/-- **The ledger of a run in the world `w`** with the annotations `A`: the program of `w`, the
universe `U`, the base heap `heapB`, the room `Dr` of its runs and the determinism `StepDone w` of the
abstract step. -/
def lΛ (w : World) (A : Annotations) (N : Nat) (U : Univ) (heapB : eval.heap.Heap)
    (Dr : Place → Nat) : Ledg :=
  ⟨w.ctx.prog, A, N, U, heapB, Dr, QueryAStep.StepDone w⟩

/-- The two short-circuit scans have the same accounting. -/
def Junction (x : Expr) : Prop := ∃ xs, x = .and xs ∨ x = .or xs

/-- The remaining computed-place charges for a run. -/
structure RunLedgerS (w : World) (G : List Key → Prop) (Ask : List Key → Place → Prop)
    (Kg Kel Dk Dm De Df : Place → Nat) : Prop where
  run : ∀ T a π, G T → Ask T a → Done w T a π →
    ¬ π.expr.IsSizeOf → ¬ Junction π.expr → RunCost w Kg Kel Dk Dm De Df π

/-- **The ledger of a run with its abstract step** (`RunLedgerS` and `AbstractStepSpecG` at `Da`
against the objects of the `given`s). For `query` and `must` the step is
`abstractStepSpecG_queryDx` / `abstractStepSpecG_mustDx` at `Da = drAS .. (dxOf ..) ..`.
The entry constructs both ledgers using `qPremises_holds`. -/
structure RunLedgerB (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (wid : Bool) (G : List Key → Prop) (Ask : List Key → Place → Prop) (N : Nat)
    (U : Univ) (heapB : eval.heap.Heap) (Dr : Place → Nat) (Wk : Key → Prop)
    (Da Kg Kel Dk Dm De Df : Place → Nat)
    (starts : List Key → Place → Prop := fun _ _ => False) : Prop where
  run : ∀ T a π, G T → Ask T a → Done w T a π → RunCover U T w Da Kg Kel Dk Dm De Df π
  walk : ∀ t R, Wk R → R ∈ U.reached t → WalkObjects (walkUnivAt U t) w false R
  ask : AskCover nodes w.ctx.prog A N U w wid Wk G Ask
  startSlot : ∀ t p, G t → starts t p → EnsureFunds U w G t p
  ok : LedgOk (lΛ w A N U heapB Dr)
  step : QueryAStep.OwnStepSpecG nodes ctx w A N Da (QueryAStep.givenOg w)

/-- The ledger with the run's table and heap charges. The two public entries
construct these fields from their widening and accepting universes. -/
structure RunLedger (nodes : List ir.program.Node) (ctx : eval.context.Ctx) (w : World)
    (A : Annotations) (wid : Bool) (G : List Key → Prop) (Ask : List Key → Place → Prop) (N : Nat)
    (U : Univ) (heapB : eval.heap.Heap) (Dr : Place → Nat) (Wk : Key → Prop)
    (Da Kg Kel Dk Dm De Df : Place → Nat)
    (starts : List Key → Place → Prop := fun _ _ => False) : Prop
    extends RunLedgerB nodes ctx w A wid G Ask N U heapB Dr Wk Da Kg Kel Dk Dm De Df (starts := starts) where
  tables : wid = true → ∀ T, G T → TabCover U w T
  reached : ∀ T, G T → (U.reached T).card ≤ U.rmax
  og : ∀ π ∈ U.runs, ∀ x ∈ QueryAStep.givenOg w π, x ∈ U.obj
  robj : ∀ T, G T → (U.robj T).card ≤ objectRoom w.ctx.prog A N

/-- **The rooms of `close` in the ledger** from the state `W0 heap0 ps0 T0`: the vectors of the
machine at every visit (`VRoomL`, the premise `hroomS` of `close_closedL`). -/
def CloseRoomL (nodes : List ir.program.Node) (Λ : Ledg) (ctx : eval.context.Ctx) (w : World)
    (π₀ : Place) (kind : ClosureKind) (W0 : eval.query.world.World) (heap0 : eval.heap.Heap)
    (ps0 : List Place) (T0 : List Key) : Prop :=
  ∀ W heap ps T M a, MStepL nodes Λ ctx w true (GR w π₀) W0 heap0 ps0 T0 W heap ps T .physical →
    CloseInvL nodes Λ ctx w true π₀ ctx.request.values.val kind W heap ps T M a →
    ∀ n σ, n < a.nodes → σ ∈ a.places n → VRoomL Λ.P Λ.A Λ.N w M a σ
        (FinishedVisitReads nodes Λ ctx w true π₀ σ)

/-- The facts of a context of the Rust that do not depend on the heap, against a planned context of
the Lean. -/
structure CtxFacts (ctx : eval.context.Ctx) (c : Ctx) : Prop where
  prog : ProgramRep ctx.program c.prog
  ann : AnnRep ctx.annotations c.prog c.ann
  wfProg : WfProgram ctx.program
  wfAnn : WfAnnotations ctx.annotations
  tables : TablesRep ctx.program ctx.annotations ctx.tables
  ord : ReqOrdered ctx
  repr : c.Representable
  δ : c.δ = δRust

/-- A context that stands for a Lean context and is well formed (`CtxRep`, `WfCtx`) has the facts
`CtxFacts`. -/
theorem ctxFacts_of {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hr : CtxRep ctx heap c) (hw : WfCtx ctx heap) (hc : c.Representable) (hδ : c.δ = δRust) :
    CtxFacts ctx c :=
  ⟨hr.1, hr.2.1, hw.1, hw.2.1, hw.2.2.2.2, hw.2.2.2.1.1, hc, hδ⟩

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}
  {ctx : eval.context.Ctx}

theorem CtxFacts.agree (F : CtxFacts ctx c) (hS : Setup c A L) :
    Encode.CtxAgree ctx c.prog c.ann := by
  obtain rfl := hS.ann
  exact ⟨F.prog, F.tables, hS.planned.haccepted.hshaped, hS.planned.haccepted.hscope.1,
    Encode.partsBelow_of_wf F.wfProg.1⟩

theorem CtxFacts.wctx (F : CtxFacts ctx c) (hS : Setup c A L) (Ch : Place → Prop) :
    WCtx ctx.program.exprs.nodes.val ctx (c.wideningCh A L Ch) :=
  ⟨F.agree hS, F.repr.1, rfl⟩

theorem CtxFacts.site (F : CtxFacts ctx c) (hS : Setup c A L) :
    SiteSpec ctx.program.exprs.nodes.val ctx (c.widening A L) := by
  have E := env_widening hS
  have htyped : WellTyped (c.widening A L).ctx.prog (c.widening A L).ctx.ann := by
    obtain rfl := hS.ann
    exact hS.planned.haccepted.htyped
  exact siteSpec_holds (F.agree hS) fun k dd hk => by
    obtain ⟨D', hD'⟩ := site_def_w E htyped hk
    have := (List.getElem?_eq_some_iff.mp hD').1
    have h2 : (c.widening A L).ctx.prog.definitions.length < nameLimit := F.repr.1.2.2.1.1
    omega

/-- **`ensure` in the run of the entry `e` of `query`, in the ledger** (`ensure_asked_L` with its
world facts discharged, the walks from their covers: `walkWildF_holds`, `walkLedger_holds`). -/
theorem ensure_entry (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (F : CtxFacts ctx c) {Kk : Nat} (hKF : KeyFit (c.widening A L) A Kk) {N : Nat} {U : Univ}
    {heapB : eval.heap.Heap} {Dr : Place → Nat} {Wk : Key → Prop}
    {Da Kg Kel Dk Dm De Df : Place → Nat}
    {M atOf ks Xr CI pb} (hU : UnivRun U (c.widening A L) A M atOf ks Xr CI pb)
    (R : RunLedger ctx.program.exprs.nodes.val ctx (c.widening A L) A true (QRun c A L e)
      (QAsk c A L e) N U heapB Dr Wk Da Kg Kel Dk Dm De Df
      (starts := CallerAsk (c.widening A L) e.place)) (π : Place) :
    EnsureAtL ctx.program.exprs.nodes.val (c.widening A L).ctx.prog A N U heapB ctx (c.widening A L)
      A true (QueryAStep.StepDone (c.widening A L)) (QRun c A L e) (CallerAsk (c.widening A L) e.place) π := by
  have hQW := QueryAStep.qWorld_widening hS
  have hset : Setup (c.widening A L).ctx (c.widening A L).ctx.ann L := by
    obtain rfl := hS.ann; exact hS
  exact ensure_asked_L hS hT he F.wfProg.1 R.ok.h64 R.ok.fits R.ok.bound rfl hQW
    (QueryAStep.qWorld_family hQW) (QueryDepthW.Family.famW_widening hS)
    (Record.rowsPinned_widening hS) F.repr F.δ hset hKF R.step R.og (F.wctx hS _) F.ann F.wfProg
    F.wfAnn rfl F.ord hU.units
    (fun t _ => walkWildF_holds (env_widening hS) R.ok.h64 (R.ok.fits.current R.ok.bound t) F.wfProg.1 (F.wctx hS _)
      R.ok.walkRoom (requestedUnit_walk hU.units))
    (classWalkLedger_holds (env_widening hS) R.ok.h64 R.ok.fits F.wfProg.1 (F.wctx hS _)
      R.ok.walkRoom R.ok.bound R.walk) (F.site hS) R.ask R.run π (fun t run ask => ⟨ask.1,R.startSlot t π run ask⟩)

/-- **`close` at the place of an entry of an answer of `total`, in the ledger**, in the world of
`query`: the premises of `close_closedL` from the context, the entry and the run; left: the ledger
of the run (`RunLedger`), `KeyFit`, `GlobLedgerRun`, the covers (`PlaceCover`, `RouteCover`), the state
of the world before (`MWorldL`) and the rooms of the machine (`CloseRoomL`). -/
theorem close_entry (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    (F : CtxFacts ctx c) {Kk : Nat} (hKF : KeyFit (c.widening A L) A Kk) {N : Nat} {U : Univ}
    {heapB : eval.heap.Heap} {Dr : Place → Nat} {Wk : Key → Prop}
    {Da Kg Kel Dk Dm De Df : Place → Nat}
    {M atOf ks Xr CI pb} (hU : UnivRun U (c.widening A L) A M atOf ks Xr CI pb)
    (R : RunLedger ctx.program.exprs.nodes.val ctx (c.widening A L) A true (QRun c A L e)
      (QAsk c A L e) N U heapB Dr Wk Da Kg Kel Dk Dm De Df
      (starts := CallerAsk (c.widening A L) e.place))
    (hGL : GlobLedgerPrefix ctx.program.exprs.nodes.val (lΛ (c.widening A L) A N U heapB Dr) ctx
      (c.widening A L) A true e.place)
    (hUC : ∀ T σ, QRun c A L e T → (∃ ρ, Asked (c.widening A L) T e.place ρ ∧
      Done (c.widening A L) T ρ σ) → HoldF (Region (c.widening A L)) σ.frame →
      σ ∈ U.slots T → PlaceCover U (c.widening A L) (QRun c A L e) T σ
        (fun read => MayReadOwn (c.widening A L) σ read ∧ ∃ t, QRun c A L e t ∧ read ∈ U.slots t))
    {k : eval.query.machine.Closure} {kind : ClosureKind} (hk : KindRep k kind)
    {W0 : eval.query.world.World} {heap0 : eval.heap.Heap} {ps0 : List Place} {T0 : List Key}
    (hW0 : MWorldL ctx.program.exprs.nodes.val (lΛ (c.widening A L) A N U heapB Dr) ctx
      (c.widening A L) true (QRun c A L e) W0 heap0 ps0 T0) (hU0 : RouteCover U T0 0 e.place)
    {q : eval.outcome.Place}
    (hq : PlaceRep ctx.program.exprs.nodes.val heap0 q e.place)
    (counts : QueryTop.VisitCounts ctx (c.widening A L) true e.place c.prog A N)
    (prior : QueryTop.OrdinaryBalance ctx (c.widening A L) true e.place .query (QRun c A L e) T0 ps0 ∅)
    (hroom : CloseRoomL ctx.program.exprs.nodes.val (lΛ (c.widening A L) A N U heapB Dr) ctx
      (c.widening A L) e.place kind W0 heap0 ps0 T0) :
    eval.query.machine.close W0 heap0 q k ⦃ r => ∃ ps T a,
      MStepL ctx.program.exprs.nodes.val (lΛ (c.widening A L) A N U heapB Dr) ctx (c.widening A L)
        true (QRun c A L e) W0 heap0 ps0 T0 r.2.1 r.2.2 ps T .physical ∧
      WfHeap ctx.program.exprs.nodes.val r.2.2 ∧
      ClosedRep ctx.request.values.val r.2.2 ps r.1 a ∧ ClosedSem (c.widening A L) a e.place kind ∧
      StartsPrefix ctx (c.widening A L) true e.place (QRun c A L e) W0 heap0 q k ps0 T0 ps T ∧
      QueryTop.VisitInputBalance ctx (c.widening A L) true e.place kind (QRun c A L e) ps0 T0 W0 heap0 q k r.2.1 r.2.2 r.1 ps T ∧
      ∃ M, CloseInvL ctx.program.exprs.nodes.val (lΛ (c.widening A L) A N U heapB Dr) ctx
        (c.widening A L) true e.place ctx.request.values.val kind r.2.1 r.2.2 ps T M a ⦄ := by
  have E := env_widening hS
  have hwe : WfExprs ctx.program.exprs.nodes.val := F.wfProg.1
  have hens := ensure_entry hS hT he F hKF hU R
  exact close_closedL E hwe (F.site hS) rfl (F.agree hS) (openOf_widening c A L _)
    (fun _ h => run_goodMet E (fun _ hG _ hρ =>
      (asked_good E hG (QueryDepthW.Rank.answer_good_widening hS _ hT e he)
        (entry_region_widening hS hT he) hρ).2) h) (R.tables rfl) hGL rfl counts
    (askOk_query' hS hT he) hens hUC
    (QueryDepthW.Rank.answer_good_widening hS _ hT e he)
    (entry_region_widening hS hT he) (entry_noZ hS hT he) (entry_rootless hS hT he)
    (tab_entry (w := c.widening A L) hT he) hk hW0 hU0 hq prior hroom

end Lemma.Link.QueryTop
