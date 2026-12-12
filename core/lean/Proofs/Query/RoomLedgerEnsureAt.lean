module
public import Proofs.Query.RoomLedgerUnitObjects
public import Proofs.Query.RoomLedgerEnsure
public import Proofs.Query.RoomLedgerCompute
public import Proofs.Query.RustWorldEnsure9

/-! The room of `ensure` and `compute` together, route B (rd-run-16): `ensure` in the ledger for a
place that the run of `query` or `must` asks for, with `compute` from `computeLedger_L`
(RoomLedgerCompute.lean). `compute` in the Rust does not call `ensure`, so no induction on the rank
is needed (the induction of RustWorldEnsure8 and its rd-run-8 ledger form are gone). The room is
`18 * S + 2 ^ 34 ≤ Usize.max`, the same for every place. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryWorld

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Link.QueryTable
  Lemma.Link.QueryCanon Lemma.Link.RoomLedger Lemma.Ir.Room

/-- The caller supplies membership for its start operands. The internal asks used
for canonicalization have a model (`CanonModel`) whose tables are tables of `G` and whose
ledger is covered (`CanonCover`, with the roots `Wk` the walks start at). -/
structure AskCover (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat)
    (U : Univ) (w : World) (wid : Bool) (Wk : Key → Prop) (G : List Key → Prop)
    (Ask : List Key → Place → Prop)
    : Prop where
  canon : ∀ T ρ, G T → Ask T ρ →
    ∃ H : List Key → Prop, CanonModel w wid H ρ ∧ CanonCover nodes P A N U w Wk H ρ ∧ H T ∧
      ∀ T', H T' → G T'

section Joint

variable {w : World} {A' : Annotations} {L : Limits}
  {nodes : List ir.program.Node} {P : Program} {A : Annotations} {N : Nat} {U : Univ}
  {heapB : eval.heap.Heap} {ctx : eval.context.Ctx} {wid : Bool} {Wk : Key → Prop}
  {G : List Key → Prop} {Ask : List Key → Place → Prop} {D : Finset Place}
  {SD : Place → List Place → Prop}

/-- **`ensure` is right for the entry `π` in the ledger** (the statement of `ensure_ledger_spec`
for one place, in a world of the context `ctx`), with the ghost of the runs (`GhostInv`). -/
def EnsureAtL (nodes : List ir.program.Node) (P : Program) (A : Annotations) (N : Nat) (U : Univ)
    (heapB : eval.heap.Heap) (ctx : eval.context.Ctx) (w : World) (A' : Annotations) (wid : Bool)
    (SD : Place → List Place → Prop) (G : List Key → Prop) (Ask : List Key → Place → Prop)
    (π : Place) : Prop :=
  ∀ (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
    (rs0 : Runs) (ob0 : List SObj) (eg0 : Place → List Place) (p : eval.outcome.Place),
    W0.ctx = ctx →
    RequestRep heap0 ctx.request w.ctx.req → WfHeap nodes heap0 → CellsSmall heap0 →
    WorldLedger nodes P A N (U.current T0) heapB heap0 W0 w wid ps0 T0 rs0 ob0 ps0.toFinset →
    PrefixSlots G (fun t p => p ∈ U.slots t) T0 ps0 →
    GhostInv nodes SD w heap0 W0 ps0 rs0 eg0 (fun _ => False) → G T0 →
    PlaceRep nodes heap0 p π → Ask T0 π →
    (∀ (i : Nat) (σ : Place), W0.waiting.val[i]? = some true → ps0[i]? = some σ →
      ν w A' π < ν w A' σ) →
    W0.wanted.val = [] → 18 * S P A N + 2 ^ 34 ≤ Usize.max →
    eval.query.world.World.ensure W0 heap0 p ⦃ r =>
      HeapExtends heap0 r.2.2 ∧ WfHeap nodes r.2.2 ∧ CellsSmall r.2.2 ∧ r.2.1.ctx = W0.ctx ∧
      (MemoKeep W0 r.2.1 ∧ EnsureRun (ledgerCheck P A N) W0 heap0 p r.1 r.2.1 r.2.2) ∧ KeepsW W0 r.2.1 ∧ RecKeep W0 r.2.1 ∧ r.2.1.wanted.val = [] ∧
      ∃ ps T rs ob eg, ps0 <+: ps ∧ T0 <+: T ∧ G T ∧
        EnsureControl w ps0 ps T0 T r.1 π ∧
        EnsureProduction nodes W0.ctx w wid G ps0 ps T0 T r.1 π ∧
        WorldLedger nodes P A N (U.current T) heapB r.2.2 r.2.1 w wid ps T rs ob ps.toFinset ∧
        PrefixSlots G (fun t p => p ∈ U.slots t) T ps ∧
        GhostInv nodes SD w r.2.2 r.2.1 ps rs eg (fun _ => False) ∧
        ps[r.1.val]? = some π ∧ r.2.1.finished.val[r.1.val]? = some true ⦄

/-- `ensure` is right in the ledger for a place when `compute` is right in the ledger for the
places at most as high that it computes (`ensure_ledger_spec`). -/
theorem ensureAtL_of (hn : WfExprs nodes) (E : Demand.Env w A' L) {Dr : Place → Nat}
    (h64 : Usize.max = 2 ^ 64 - 1) (hf : StaticFits P A N U Dr heapB) (bound : SlotBound P A N U) {π : Place}
    (hC : ComputeLedger nodes P A N U heapB ctx w A' wid SD G (PaidComp U w A' G Ask π))
    (hwalk : CurrentWalk nodes P A N U heapB ctx w wid Wk) (hsite : SiteSpec nodes ctx w)
    (hA : AskOk w A' wid G Ask D) (tables : ∀ T, G T → GoodMet w T) {external : List Key → Place → Prop}
    (hU : AskCover nodes P A N U w wid Wk G Ask)
    (start : ∀ T, G T → external T π → Ask T π ∧ EnsureFunds U w G T π) :
    EnsureAtL nodes P A N U heapB ctx w A' wid SD G external π := by
  intro W0 heap0 ps0 T0 rs0 ob0 eg0 p hctx hreq hw hcs h slots hgh hG hp hAsk hwait hwant hroom
  subst hctx
  obtain ⟨asked,fromCaller⟩ := start T0 hG hAsk
  refine spec_mono (ensure_ledger_spec hn E h64 hf bound hC hwalk hsite hA.mono hA.steps tables hA.inD hU.canon hw
    hcs (h.withSlots (slots _ (List.prefix_refl _) hG)) hgh hreq hG hp asked fromCaller hwait hwant hroom) ?_
  rintro r ⟨ext,wf,small,context,memo,kept,records,wanted,ps,T,rs,ob,eg,pre,grow,run,control,prod,
    ledger,ghost,slot,finished⟩
  exact ⟨ext,wf,small,context,memo,kept,records,wanted,ps,T,rs,ob,eg,pre,grow,run,control,prod,
    ledger.withSlots (fun _ mem => List.mem_toFinset.mpr mem),
    fun t extendsTable _ p mem => U.slotsMono T t extendsTable (ledger.ledger.places p mem),
    ghost,slot,finished⟩

/-- **The canonical place of the place that `ensure` finished is finished**, in the ledger. -/
theorem ensureAtL_finCanon {π : Place}
    (h : EnsureAtL nodes P A N U heapB ctx w A' wid SD G Ask π) :
    ∀ (W0 : eval.query.world.World) (heap0 : eval.heap.Heap) (ps0 : List Place) (T0 : List Key)
      (rs0 : Runs) (ob0 : List SObj) (eg0 : Place → List Place) (p : eval.outcome.Place),
      W0.ctx = ctx →
      RequestRep heap0 ctx.request w.ctx.req → WfHeap nodes heap0 → CellsSmall heap0 →
      WorldLedger nodes P A N (U.current T0) heapB heap0 W0 w wid ps0 T0 rs0 ob0 →
      GhostInv nodes SD w heap0 W0 ps0 rs0 eg0 (fun _ => False) → G T0 →
      PlaceRep nodes heap0 p π → Ask T0 π →
      (∀ (i : Nat) (σ : Place), W0.waiting.val[i]? = some true → ps0[i]? = some σ →
        ν w A' π < ν w A' σ) →
      W0.wanted.val = [] → 18 * S P A N + 2 ^ 34 ≤ Usize.max →
      eval.query.world.World.ensure W0 heap0 p ⦃ r => ∀ j : Usize,
        r.2.1.canon.val[r.1.val]? = some (some j) → r.2.1.finished.val[j.val]? = some true ⦄ := by
  intro W0 heap0 ps0 T0 rs0 ob0 eg0 p hctx hreq hw hcs hrep hgh hG hp hAsk hwait hwant hroom
  refine spec_mono (h W0 heap0 ps0 T0 rs0 ob0 eg0 p hctx hreq hw hcs
    (hrep.withSlots (fun _ mem => List.mem_toFinset.mpr mem))
    (fun t pre _ p mem => U.slotsMono T0 t pre (hrep.ledger.places p mem)) hgh hG hp hAsk hwait hwant
    hroom) ?_
  rintro r ⟨-, -, -, -, -, -, -, -, ps, T, rs, ob, eg, -, -, -, -, -, hr, -, -, -, hfin⟩ j hj
  exact hr.rep.canonFin r.1.val j hfin hj

end Joint

/-! ## The two runs -/

section Specs

open Lemma.Ir.QueryDepthW Lemma.Ir.QueryDepthW.Family Lemma.Ir.Record

variable {A' : Annotations} {L : Limits} {c : Lemma.Ir.Ctx} {es : List Lemma.Ir.Entry}
  {e : Lemma.Ir.Entry} {nodes : List ir.program.Node} {P : Program} {N : Nat}
  {U : Univ} {heapB : eval.heap.Heap} {ctx : eval.context.Ctx} {Wk : Key → Prop}
  {SD : Place → List Place → Prop} {Da Kg Kel Dk Dm De Df : Place → Nat}

/-- Internally the run has room for all stops and completion, and the charge of a single run. -/
def RunCover (U : Univ) (T : List Key) (w : World) (Da Kg Kel Dk Dm De Df : Place → Nat) (π : Place) : Prop :=
  retryMult w π ≤ U.mult π ∧ GivenRoots U T π ∧ RunCharge U w Da Kg Kel Dk Dm De Df π

/-- **`World::ensure` finishes a place that the run of `query` asks for, in the ledger**
(in the ledger form): `compute` from `computeLedger_L`, the abstract step in the
growing room (`AbstractStepSpecG`, its objects in `U.obj`), whose determinism is `StepDone` (sl-run-9). -/
theorem ensure_asked_L (hS : Setup c A' L) (hT : TotalLaw c (c.prog.bound A' L.rows) es)
    (he : e ∈ es) (hn : WfExprs nodes) {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1)
    (hf : StaticFits P A' N U Dr heapB) (bound : SlotBound P A' N U) (hPw : (c.widening A' L).ctx.prog = P)
    (hQW : QueryAStep.QWorld (c.widening A' L) A')
    (hFU : QueryDepthW.Family.FamilyUnobserved (c.widening A' L) A')
    (FW : QueryDepthW.Family.FamWorld (c.widening A' L) A' L) (hrows : RowsPinned (c.widening A' L))
    (hrep : (c.widening A' L).ctx.Representable) (hδ : (c.widening A' L).ctx.δ = δRust)
    (hset : Setup (c.widening A' L).ctx (c.widening A' L).ctx.ann L) {K : Nat}
    (hKF : KeyFit (c.widening A' L) A' K)
    {Og : Place → List SObj} (hAS : QueryAStep.OwnStepSpecG nodes ctx (c.widening A' L) A' N Da Og)
    (hOg : ∀ π ∈ U.runs, ∀ x ∈ Og π, x ∈ U.obj)
    (hc : WCtx nodes ctx (c.widening A' L))
    (hann : AnnRep ctx.annotations (c.widening A' L).ctx.prog (c.widening A' L).ctx.ann)
    (hwp : WfProgram ctx.program) (hwa : WfAnnotations ctx.annotations)
    (hN : nodes = ctx.program.exprs.nodes.val) (hord : ReqOrdered ctx)
    (paid : ∀ x ∈ UnitObjects (c.widening A' L), x ∈ U.obj)
    (hwalkW : ∀ T, QRun c A' L e T →
      WalkWildF nodes P A' N (U.current T) heapB ctx (c.widening A' L) true T
        (FundedUnit (U.current T) (c.widening A' L) (RequestedUnit (c.widening A' L))))
    (hwalk : CurrentWalk nodes P A' N U heapB ctx (c.widening A' L) true Wk)
   
    (hsite : SiteSpec nodes ctx (c.widening A' L))
    (hU : AskCover nodes P A' N U (c.widening A' L) true Wk (QRun c A' L e) (QAsk c A' L e))
    (hRC : ∀ T a π, QRun c A' L e T → QAsk c A' L e T a → Done (c.widening A' L) T a π →
      RunCover U T (c.widening A' L) Da Kg Kel Dk Dm De Df π) {external : List Key → Place → Prop}
    (π : Place) (start : ∀ t, QRun c A' L e t → external t π →
      QAsk c A' L e t π ∧ EnsureFunds U (c.widening A' L) (QRun c A' L e) t π) :
    EnsureAtL nodes P A' N U heapB ctx (c.widening A' L) A' true (QueryAStep.StepDone (c.widening A' L)) (QRun c A' L e)
      external π :=
  ensureAtL_of hn (env_widening hS) h64 hf bound
    (computeLedger_L (Pc := PaidComp U (c.widening A' L) A' (QRun c A' L e) (QAsk c A' L e) π) (env_widening hS) h64 hf bound hPw hQW hFU FW hrows hrep hδ hset hKF hAS hOg hc
      hann hwp hwa hN hord (openOf_widening c A' L _) hwalkW
      (fun T τ hG hP _ => by
        obtain ⟨⟨-, ρ, hρ, hdρ⟩,pay⟩ := hP
        obtain ⟨hR, hg⟩ := reachedGood_query hS hT he T ρ τ hG hρ hdρ
        obtain ⟨h1, roots, h2⟩ := hRC T ρ τ hG hρ hdρ
        exact ⟨hR, hg, h1, h2, requestedUnit_given paid hR, roots, pay hG⟩))
    hwalk hsite (askOk_query' hS hT he) (fun _ run => (run_query hS hT he run).1) hU start

/-- **`World::ensure` finishes a place that the run of `must` asks for, in the ledger**
(in the ledger form). -/
theorem ensure_askedM_L (hS : Setup c A' L) (hT : TotalLaw c (c.prog.bound A' L.rows) es)
    (he : e ∈ es) (hn : WfExprs nodes) {Dr : Place → Nat} (h64 : Usize.max = 2 ^ 64 - 1)
    (hf : StaticFits P A' N U Dr heapB) (bound : SlotBound P A' N U) (hPw : (c.accepting A' L).ctx.prog = P)
    (hQW : QueryAStep.QWorld (c.accepting A' L) A')
    (hFU : QueryDepthW.Family.FamilyUnobserved (c.accepting A' L) A')
    (FW : QueryDepthW.Family.FamWorld (c.accepting A' L) A' L) (hrows : RowsPinned (c.accepting A' L))
    (hrep : (c.accepting A' L).ctx.Representable) (hδ : (c.accepting A' L).ctx.δ = δRust)
    (hset : Setup (c.accepting A' L).ctx (c.accepting A' L).ctx.ann L) {K : Nat}
    (hKF : KeyFit (c.accepting A' L) A' K)
    {Og : Place → List SObj} (hAS : QueryAStep.OwnStepSpecG nodes ctx (c.accepting A' L) A' N Da Og)
    (hOg : ∀ π ∈ U.runs, ∀ x ∈ Og π, x ∈ U.obj)
    (hc : WCtx nodes ctx (c.accepting A' L))
    (hann : AnnRep ctx.annotations (c.accepting A' L).ctx.prog (c.accepting A' L).ctx.ann)
    (hwp : WfProgram ctx.program) (hwa : WfAnnotations ctx.annotations)
    (hN : nodes = ctx.program.exprs.nodes.val) (hord : ReqOrdered ctx)
    (hwalkW : ∀ T, MRun c A' L e T →
      WalkWildF nodes P A' N (U.current T) heapB ctx (c.accepting A' L) false T
        (FundedUnit (U.current T) (c.accepting A' L) (RequestedUnit (c.accepting A' L))))
    (hwalk : CurrentWalk nodes P A' N U heapB ctx (c.accepting A' L) false Wk)
   
    (hsite : SiteSpec nodes ctx (c.accepting A' L))
    (hU : AskCover nodes P A' N U (c.accepting A' L) false Wk (MRun c A' L e) (MAsk c A' L e)
)
    (startSlot : ∀ T σ, MRun c A' L e T → AskedMust (c.accepting A' L) T e.place σ → EnsureFunds U (c.accepting A' L) (MRun c A' L e) T σ)
    (hRC : ∀ T a π, MRun c A' L e T → MAsk c A' L e T a → Done (c.accepting A' L) T a π →
      RunCover U T (c.accepting A' L) Da Kg Kel Dk Dm De Df π) (π : Place) :
    EnsureAtL nodes P A' N U heapB ctx (c.accepting A' L) A' false (QueryAStep.StepDone (c.accepting A' L)) (MRun c A' L e)
      (fun T => AskedMust (c.accepting A' L) T e.place) π :=
  ensureAtL_of hn (env_accepting hS) h64 hf bound
    (computeLedger_L (Pc := PaidComp U (c.accepting A' L) A' (MRun c A' L e) (MAsk c A' L e) π) (env_accepting hS) h64 hf bound hPw hQW hFU FW hrows hrep hδ hset hKF hAS hOg hc
      hann hwp hwa hN hord (openOf_accepting c A' L _) hwalkW
      (fun T τ hG hP _ => by
        obtain ⟨⟨-, ρ, hρ, hdρ⟩,pay⟩ := hP
        obtain ⟨hR, hg⟩ := reachedGood_must hS hT he T ρ τ hG hρ hdρ
        obtain ⟨h1, roots, h2⟩ := hRC T ρ τ hG hρ hdρ
        exact ⟨hR, hg, h1, h2, requestedUnit_given (by
          rw [unitObjects_accepting]
          exact fun x h => False.elim h) hR, roots, pay hG⟩))
    hwalk hsite (askOk_must' hS hT he) (fun _ run => (run_must hS hT he run).1) hU (fun T run need => ⟨⟨π,need,.entry⟩,startSlot T π run need⟩)

end Specs

end Lemma.Link.QueryWorld
