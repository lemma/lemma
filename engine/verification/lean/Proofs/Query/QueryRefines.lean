module
public import Proofs.Query.MustEntry
public import Proofs.Query.RoomCountMustRoomL
public import Proofs.Query.QueryKeyFit
public import Proofs.Machine.Eval
public import Proofs.Query.RoomLedgerEntryReads
public import Proofs.Query.RoomLedgerChooseSite
public import Proofs.Query.RoomCountRenOwn
public import Proofs.Query.RoomLedgerEntryMustOrigins
public import Proofs.Query.RoomCountCntMustSplitComputed
public import Proofs.Query.RoomCountCntMustSplitReceiver
public import Proofs.Query.QueryAStepOther
public import Proofs.Query.RoomLedgerEntryPrefix
public import Proofs.Query.RoomLedgerRegionCount
public import Proofs.Query.RoomLedgerStepSearch

/-! The refinements of the public query and must operations for entries of total. The entry
constructs both table-dependent universes, proves their static heap bounds, and derives the root
and request-object charges. Each class walk uses the current table. Both directions of each swap
are charged together at compatible prefixes. Actual supplied factors determine the wildcard
walks. Both ledgers and the charges for every constructor follow from setup and the total law. -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryTop

open Lemma.Link Lemma.Ir Lemma.Ir.Demand Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Link.QueryClose Lemma.Link.RoomLedger

variable {c : Ctx} {L : Limits} {es : List Entry} {e : Entry}

/-- **The bounds at an entry**: the keys of the forced instances (`KeyFit`) in the world of `query`
(at `Kq`) and in the world of `must` (at `Km`), and the bound `K` of the forms of the places that
`must` finishes (`MustLen`). They hold with `Kq = Km = 2^20` and `K = 2^28` (`qBounds_holds`); the
room phase may take any bounds for which they hold. -/
structure QBounds (c : Ctx) (L : Limits) (e : Entry) (Kq Km K : Nat) : Prop where
  keysQ : KeyFit (c.widening c.ann L) c.ann Kq
  keysM : KeyFit (c.accepting c.ann L) c.ann Km
  len : MustLen c c.ann L e K

/-- **The bounds hold** with `Kq = Km = 2^20` (`keyFit_widening`, `keyFit_accepting`) and
`K = 2^28` (`mustLen_holds`). -/
theorem qBounds_holds {c : Ctx} {L : Limits} {es : List Entry} {e : Entry} (hS : Setup c c.ann L)
    (hT : TotalLaw c (c.prog.bound c.ann L.rows) es) (he : e ∈ es) (hc : c.Representable) :
    QBounds c L e (2 ^ 20) (2 ^ 20) (2 ^ 28) :=
  ⟨keyFit_widening hS, keyFit_accepting hS, mustLen_holds hS hT he hc⟩

/-- **The roots charged against the tables of the run of `query`** (rd-run-27): the premises of
`UnivRun.robj_card` that the context does not give, at every table of the run: the roots `Xr T` on
the way under the first root met of each class of `T` (`RootsWay`), sited and within the rows, the
canonical instances `CI T` instances of the walks with their roots first met in `T`, and `pb` a
root of each root or `0`. -/
def UnivRootsQ (c : Ctx) (L : Limits) (e : Entry) (Xr : List Key → Finset Key)
    (CI : List Key → Finset Instance) (pb : Key → Nat) : Prop :=
  ∀ T, QRun c c.ann L e T →
    RoomCount.RootsWay (c.widening c.ann L) c.ann c.req (firstMet (c.widening c.ann L) T) (Xr T) ∧
      (∀ R ∈ Xr T, Sited (c.widening c.ann L) R) ∧ (∀ R ∈ Xr T, Key.rows R ≤ L.rows) ∧
      (∀ J ∈ CI T, WalkInst (c.widening c.ann L) J ∧ RootsFirst (c.widening c.ann L) T J.path) ∧
      ∀ R ∈ Xr T, pb R = 0 ∨ RootAt R (pb R)

/-- The static catalogue for route keys can span incompatible sibling
choices. Only counted frames contribute relative keys. Its size is never
used to pay for physical IDs. -/
noncomputable def routeSites {A : Annotations} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) : Finset Place :=
  (QD hS hT he).filter (fun p => FrameHold.HoldF (RoomCount.CW (c.widening A L) A) p.frame)

theorem routeSite_of_slot {A : Annotations} (hS : Setup c A L)
    (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es) {U : Univ}
    (schedule : SlotSchedule U .query (c.widening A L) e.place (QRun c A L e)
      (ChargeableRecord (c.widening A L) A)) {T t p} (run : QRun c A L e T)
    (stack : OnStack (c.widening A L) (QAsk c A L e) T p)
    (ok : QRun c A L e t) (slot : p ∈ U.slots t) : p ∈ routeSites hS hT he := by
  obtain ⟨_,pre,_,paid⟩ := (schedule.1 t p).mp slot
  exact Finset.mem_filter.mpr ⟨(askOk_query' hS hT he).inD T p run stack,
    (RoomCount.ids_cw_widening hS hT he (run_query hS hT he ok).2.1
      (fun _ _ (h : ChargeableRecord _ _ _ _) => h.1) (paid _ pre ok)).2⟩

/-- Relative keys depend on the frame catalogue. Route objects are bounded
independently by the regional catalogue. -/
theorem robjQ (hS' : Setup c c.ann L) (hT' : TotalLaw c (c.prog.bound c.ann L.rows) es) (he : e ∈ es)
    {U : Univ} {M : Memo} {atOf : Key → RoomCount.ReadAt} {ks : List Key}
    {Xr : List Key → Finset Key} {CI : List Key → Finset Instance} {pb : Key → Nat} {N : Nat}
    (hU : UnivRun U (c.widening c.ann L) c.ann M atOf ks Xr CI pb) (hR : UnivRootsQ c L e Xr CI pb)
    (hP : U.places = routeSites hS' hT' he) (hN : N = L.rows)
    (hraw : U.rawRoutes.card ≤ routeRoom c.prog c.ann L.rows) :
    ∀ T, QRun c c.ann L e T → (U.robj T).card ≤
      objectRoom (c.widening c.ann L).ctx.prog c.ann N := by
  intro T hT1
  obtain ⟨hX, hs, hrows, hCI, hpb⟩ := hR T hT1
  subst hN
  refine hU.robj_card (env_widening hS') (r := c.req) (fun _ _ h => h) hS'.intake.2.2
    (Demand.run_query hS' hT' he hT1).1 hX hs hrows hCI hpb ?_ hraw
  rw [hP]
  exact RoomCount.givenRelCount_way (env_widening hS') (fun k hk => RoomCount.req_noZero hS' k hk)
    (fun p mem => (Finset.mem_filter.mp mem).2) hX hs hrows

/-- The static site filter keeps every actual computation, including sites
reached on mutually incompatible runs. Both entry modes supply asked frames. -/
theorem EntrySets.computedSite {w : World} {A : Annotations} {L : Limits}
    {T : List Key} {a p : Place} (s : EntrySets) (E : Env w A L) (met : GoodMet w T)
    (raw : FramesSitedProof.HoldF (Region w) a.frame) (done : Done w T a p)
    (good : GoodP w A p) : p ∈ s.sites w A ↔ p ∈ s.runs := by
  have frame := (loop_inv E met (firstMet_choice E (goodMet_roots met)) done.choose_spec.1 raw
    (fixedIn_zero T _)).1
  exact ⟨fun h => (Finset.mem_filter.mp h).1,
    fun h => Finset.mem_filter.mpr ⟨h,good,(region_inst frame.instance').1⟩⟩

/-- The static sites pay for reading a given at any representative.
The choice of request object is common to all computations at its key. -/
theorem ogQ (hS : Setup c c.ann L)
    {U : Univ} {atOf : Key → RoomCount.ReadAt} {ks : List Key} {Xr : List Key → Finset Key}
    {CI : List Key → Finset Instance} {pb : Key → Nat}
    (hU : UnivRun U (c.widening c.ann L) c.ann (QuerySearch.worldMemo (c.widening c.ann L)) atOf ks
      Xr CI pb)
    (hks : ∀ k, c.req k ≠ none → k ∈ ks)
    (hat : ∀ π ∈ U.runs, ∀ k a, GivenAt c.prog π k a → ∃ π' ∈ U.runs, GivenAt c.prog π' k (atOf k))
    (sites : ∀ π ∈ U.runs, GoodP (c.widening c.ann L) c.ann π ∧
      Ren.MS c.evidence π.frame.instance.definition π.frame.instance.path) :
    ∀ π ∈ U.runs, ∀ x ∈ QueryAStep.givenOg (c.widening c.ann L) π, x ∈ U.obj := by
  intro π hπ x hx
  apply hU.reqSub
  rw [hU.req]
  exact List.mem_toFinset.mpr (givenOg_sub_sreq (w := c.widening c.ann L) (L := L)
    hS hS.intake.1 sites hat hks π hπ x hx)

/-- The final static cases at a widening entry, discharged by `choose_static`. The entry constructs the object
and table sets and charges the global root at each table. Read coverage uses the table returned
by ensure for that read. -/
structure QLedgerQ (c : Ctx) (L : Limits)
    (N : Nat)
    (Cr Cost : Place → Nat) : Prop where
  stat : ∀ π, OutcomeReach.Reached (c.widening c.ann L) c.ann π → ¬ π.IsElement →
    ¬ π.expr.IsSizeOf → ¬ QueryAStep.KeyRule π.expr → ¬ AbsStep.Folded π.expr → ¬ ListRule π.expr →
    ¬ Immediate π.expr → ¬ Fam.nameBinder π.expr → ¬ π.expr.IsGiven → ¬ Fam.project π.expr →
    ¬ QueryAStep.ListPair π.expr → ¬ Fam.unit π.expr →
      QueryAStep.StepStatic (c.widening c.ann L) c.ann N Cr Cost
        (QueryAStep.keyedCost (c.widening c.ann L)) π

/-- The projections at each actual must table pay its per-run stack charge. -/
theorem mustRoom_of {hS : Setup c c.ann L} {hT : TotalLaw c (c.prog.bound c.ann L.rows) es}
    {he : e ∈ es} {K : Nat} (hK : K ≤ Usize.max) : MustRoom hS hT he K := by
  refine ⟨fun Tf run => ?_, hK⟩
  exact RoomCount.MustSplit.mustCountT_split hS hT he run (rec := ARec.Rep (c.accepting c.ann L))
    (fun _ _ h => h) (RoomCount.MustSplit.projectionCounts_of_run hS hT he run)

/-- The corresponding abstract step charges in the accepting world. -/
structure QLedgerM (c : Ctx) (L : Limits)
    (Cr Cost : Place → Nat) : Prop where
  stat : ∀ π, OutcomeReach.Reached (c.accepting c.ann L) c.ann π → ¬ π.IsElement →
    ¬ π.expr.IsSizeOf → ¬ QueryAStep.KeyRule π.expr → ¬ AbsStep.Folded π.expr → ¬ ListRule π.expr →
    ¬ Immediate π.expr → ¬ Fam.nameBinder π.expr → ¬ π.expr.IsGiven → ¬ Fam.project π.expr →
    ¬ QueryAStep.ListPair π.expr → ¬ Fam.unit π.expr →
      QueryAStep.StepStatic (c.accepting c.ann L) c.ann L.rows Cr Cost
        (QueryAStep.keyedCost (c.accepting c.ann L)) π

open RoomCount in
theorem queryRecordCounts {A : Annotations} {records : Place → ARec → Prop} (hS : Setup c A L)
    (hr : c.RequestRepresentable) (hT : TotalLaw c (c.prog.bound A L.rows) es) (he : e ∈ es)
    {T : List Key} (run : QRun c A L e T)
    (charge : ∀ τ a, records τ a → ChargeableRecord (c.widening A L) A τ a) :
    let w := c.widening A L
    PlaceCounts .query w (firstMet w T) e.place records c.prog A L.rows := by
  let w := c.widening A L
  have choice := (run_query hS hT he run).2.1
  have rep : ∀ τ a, records τ a → ARec.Rep w τ a := fun _ _ h => (charge _ _ h).1
  refine ⟨canon_widening_exact hS hT he choice rep,
    widening_sup_of_size_origin hS hr hT he choice rep (fun _ _ h => (charge _ _ h).2), ?_⟩
  apply (widening_source_budget hS hT he run rep).joint (widening_paid_outputs hS hT he choice rep)
    (QueryDepthW.Family.famW_widening hS) (env_widening hS) rfl hS.intake.2.2 rep
  · intro τ a ens selected
    exact (charge _ _ selected).2
      (ids_cw_widening hS hT he choice rep (ids_of_ens ens)).1
  · intro τ id nc
    obtain ⟨good, frame⟩ := ids_cw_widening hS hT he choice rep id
    exact ⟨good, CntS.legitA_of_cw frame⟩

open RoomCount in
theorem queryEntryCounts {ctx : eval.context.Ctx} (hS : Setup c c.ann L)
    (hr : c.RequestRepresentable) (hT : TotalLaw c (c.prog.bound c.ann L.rows) es) (he : e ∈ es)
    {T : List Key} (run : QRun c c.ann L e T) :
    let w := c.widening c.ann L
    PlaceCounts .query w (firstMet w T) e.place (EntryFinRec ctx c c.ann L e) c.prog c.ann L.rows :=
  queryRecordCounts hS hr hT he run (fun _ _ h => EntryRunRec.chargeable h (env_widening hS))

open RoomCount in
theorem mustRecordCounts {records : Place → ARec → Prop} (hS : Setup c c.ann L)
    (hT : TotalLaw c (c.prog.bound c.ann L.rows) es) (he : e ∈ es)
    {T : List Key} (run : MRun c c.ann L e T)
    (charge : ∀ τ a, records τ a → ChargeableRecord (c.accepting c.ann L) c.ann τ a) :
    let w := c.accepting c.ann L
    PlaceCounts .must w (firstMet w T) e.place records
      c.prog c.ann L.rows := by
  let w := c.accepting c.ann L
  have choice := (run_must hS hT he run).2.1
  have rep : ∀ τ a, records τ a → ARec.Rep w τ a := fun _ _ h => (charge _ _ h).1
  refine ⟨canon_accepting_exact hS hT he choice rep,
    (accepting_sup_zero c c.ann L e _ records).le (Nat.zero_le _), ?_⟩
  apply (must_source_budget hS hT he run rep).joint (must_paid_outputs hS hT he choice rep)
    (QueryDepthW.Family.famW_accepting hS) (env_accepting hS) rfl
    (accepting_request_rows c c.ann L) rep
  · intro τ a ens selected
    exact (charge _ _ selected).2
      (ids_cwm_accepting hS hT he choice rep (ids_of_ens ens)).1
  · intro τ id nc
    obtain ⟨good, frame⟩ := ids_cwm_accepting hS hT he choice rep id
    exact ⟨good, noncanonical_must_site frame nc⟩

open RoomCount in
theorem mustEntryCounts {ctx : eval.context.Ctx} (hS : Setup c c.ann L)
    (hT : TotalLaw c (c.prog.bound c.ann L.rows) es) (he : e ∈ es)
    {T : List Key} (run : MRun c c.ann L e T) :
    let w := c.accepting c.ann L
    PlaceCounts .must w (firstMet w T) e.place (EntryRunRec (mustCtx ctx) w false (MRun c c.ann L e))
      c.prog c.ann L.rows :=
  mustRecordCounts hS hT he run (fun _ _ h => EntryRunRec.chargeable h (env_accepting hS))

/-- Physical reservations are constructed from all admissible tables.
Both renamer charges follow from the producers of the objects below each row root.
The entry computes retry counts and the weighted run sum from single-run cell charges.
The same pair of functions witnesses the static cases and their site inequalities in both modes. -/
def QPremises : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap heap1 : eval.heap.Heap) (c : Ctx) (L : Limits)
    (rl : plan.reports.Limits) (memo : eval.outcome.Memo) (es : List Entry)
    (place : eval.outcome.Place) (e : Entry) (hS : Setup c c.ann L),
    ∀ (hT : TotalLaw c (c.prog.bound c.ann L.rows) es) (he : e ∈ es),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → c.δ = δRust →
    LimitsRep rl L → L.Representable →
    eval.total ctx heap = .ok (memo, heap1) → WfHeap ctx.program.exprs.nodes.val heap1 →
    MemoRep c ctx.program.exprs.nodes.val heap1 memo es →
    PlaceRep ctx.program.exprs.nodes.val heap1 place e.place →
    (∃ (Cr Cost : Place → Nat),
      queryCharges hS hT he
        (QueryAStep.drAS (c.widening c.ann L) (foldCr (listCr (immediateCr (nameBinderCr (givenCr (c.widening c.ann L) (projectCr (pairCr (unitCr Cr))))))))
          (foldCost (listCost (c.widening c.ann L) (immediateCost (nameBinderCost (givenCost (projectCost (pairCost (c.widening c.ann L) (unitCost Cost))))))))
          (QueryAStep.dxOf (c.widening c.ann L) (foldCr (listCr (immediateCr (nameBinderCr (givenCr (c.widening c.ann L) (projectCr (pairCr (unitCr Cr))))))))
            (foldCost (listCost (c.widening c.ann L) (immediateCost (nameBinderCost (givenCost (projectCost (pairCost (c.widening c.ann L) (unitCost Cost))))))))
            (QueryAStep.ewDb (c.widening c.ann L)))
          (QueryAStep.keyedCost (c.widening c.ann L))) ∧
        QLedgerQ c L L.rows Cr Cost) ∧
    ∃ (Cr Cost : Place → Nat),
      mustCharges hS hT he
        (QueryAStep.drAS (c.accepting c.ann L) (foldCr (listCr (immediateCr (nameBinderCr (givenCr (c.accepting c.ann L) (projectCr (pairCr (unitCr Cr))))))))
          (foldCost (listCost (c.accepting c.ann L) (immediateCost (nameBinderCost (givenCost (projectCost (pairCost (c.accepting c.ann L) (unitCost Cost))))))))
          (QueryAStep.dxOf (c.accepting c.ann L) (foldCr (listCr (immediateCr (nameBinderCr (givenCr (c.accepting c.ann L) (projectCr (pairCr (unitCr Cr))))))))
            (foldCost (listCost (c.accepting c.ann L) (immediateCost (nameBinderCost (givenCost (projectCost (pairCost (c.accepting c.ann L) (unitCost Cost))))))))
            (QueryAStep.ewDb (c.accepting c.ann L)))
          (QueryAStep.keyedCost (c.accepting c.ann L))) ∧
        QLedgerM c L Cr Cost

/-- The two entry ledgers use the same read cap and node charge. Their
site proofs select the occurrence counts in the corresponding world. -/
theorem qPremises_holds : QPremises := by
  intro ctx heap heap1 c L rl memo es place e hS hT he hr hw hi hc hδ hL hLr htot hwf hm hp
  exact ⟨⟨chooseCr,chooseCost,query_choose_charges hS hT he,
      ⟨choose_static (env_widening hS).hyp⟩⟩,
    ⟨chooseCr,chooseCost,must_choose_charges hS hT he,
      ⟨choose_static (env_accepting hS).hyp⟩⟩⟩

/-- The facts of the run of `total` that `query` and `must` read: the answer, its law, and the
context and the heap it returns. -/
theorem total_facts (hSR : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {ctx : eval.context.Ctx} {heap heap1 : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} {es : List Entry}
    (hr : CtxRep ctx heap c) (hw : WfCtx ctx heap) (hi : InitialHeap heap)
    (hc : c.Representable) (hδ : c.δ = δRust) (hS : Setup c c.ann L)
    (htot : eval.total ctx heap = .ok (memo, heap1))
    (hm : MemoRep c ctx.program.exprs.nodes.val heap1 memo es) :
    TotalLaw c (c.prog.bound c.ann L.rows) es ∧ CtxRep ctx heap1 c ∧ WfCtx ctx heap1 ∧
      CellsSmall heap1 := by
  obtain ⟨E, m2, h2, es2, -, hev, -, -, henv, -⟩ :=
    Lemma.Machine.total_run hSR hC hdet hr hw hi hc hδ hS
  rw [hev] at htot
  obtain ⟨rfl, rfl⟩ : m2 = memo ∧ h2 = heap1 := by simpa using htot
  obtain ⟨m3, h3, hev3, -, -, hlaw⟩ := Lemma.Machine.total_proof hSR hC hdet ctx heap c L hr hw hi
    hc hδ hS
  rw [hev] at hev3
  obtain ⟨rfl, rfl⟩ : m2 = m3 ∧ h2 = h3 := by simpa using hev3
  exact ⟨hlaw es hm, henv.1, henv.2.1, henv.2.2.2.2.2.2.2.2.1⟩

/-- The actual graphs and their producer states, on exactly the inputs of QueryRefines. -/
def QueryWithBytes : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap heap1 : eval.heap.Heap) (c : Ctx) (L : Limits)
    (rl : plan.reports.Limits) (memo : eval.outcome.Memo) (es : List Entry)
    (place : eval.outcome.Place) (π : Place),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → c.δ = δRust →
    Setup c c.ann L → LimitsRep rl L → L.Representable →
    eval.total ctx heap = .ok (memo, heap1) → WfHeap ctx.program.exprs.nodes.val heap1 →
    MemoRep c ctx.program.exprs.nodes.val heap1 memo es →
    PlaceRep ctx.program.exprs.nodes.val heap1 place π → HasEntry es π →
    ∃ gn gk heap2, eval.query ctx heap1 memo place rl.rows = .ok ((gn, gk), heap2) ∧
      (∀ k, Needed c c.ann L π k ↔ (decodeGraph gn).Spells k) ∧
      (∀ k, Known c c.ann L π k ↔ (decodeGraph gk).Spells k) ∧
      GraphSizes c c.ann L π (decodeGraph gn) (decodeGraph gk) ∧
      Lemma.Machine.QueryBuffers ctx heap1 place rl.rows gn gk heap2

theorem queryWithBytes (hSR : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) :
    QueryWithBytes := by
  intro ctx heap heap1 c L rl memo es place π hr hw hi hc hδ hS hL hLr htot hwf hm hp hπ
  obtain ⟨e, he, rfl⟩ := hπ
  obtain ⟨hT, hr1, hw1, hcs1⟩ := total_facts hSR hC hdet hr hw hi hc hδ hS htot hm
  obtain ⟨⟨otherCr, otherCost, hCq, hQ⟩, -⟩ :=
    qPremises_holds ctx heap heap1 c L rl memo es place e hS hT he hr hw hi hc hδ hL hLr htot hwf hm hp
  let w := c.widening c.ann L
  let Cr := foldCr (listCr (immediateCr (nameBinderCr (givenCr w (projectCr (pairCr (unitCr otherCr)))))))
  let Cost := foldCost (listCost w (immediateCost (nameBinderCost (givenCost (projectCost (pairCost w (unitCost otherCost)))))))
  let M := queryLengths c c.ann L
  let Ck := QueryAStep.keyedCost w
  let Db := QueryAStep.ewDb w
  let s : EntrySets := ⟨queryRuns hS hT he,producerDr w M Cr Cost Ck Db⟩
  have F := ctxFacts_of hr1 hw1 hc hδ
  have E := env_widening hS
  have stat := entry_static E (key_static E (fold_static E
    (list_static (QueryDepthW.Family.famW_widening hS) (immediate_static E.hyp (nameBinder_static E.hyp (given_static E.hyp (project_static E.hyp
      (pair_static (QueryDepthW.Family.famW_widening hS) (unit_static E.hyp hQ.stat)))))))))
  let ks := (entry_request_keys hS hc.2.2).choose
  let places : Finset Place := routeSites hS hT he
  have counts := fun t (r : QRun c c.ann L e t) => queryRecordCounts hS hc.2.2 hT he r (fun _ _ h => h)
  have units := unitBudget_query hS hc.2.2
  let base := s.universe places E hS.intake.2.2 ks units .query
  have met := fun t (run : QRun c c.ann L e t) => (run_query hS hT he run).1
  have region := swap_region_query hS hT he
  let funded := reserveMemo base E hS.intake.2.2 met region
  let U := reserveSlots funded counts
  have schedule := reserveSlots_schedule funded counts
  have hU : UnivRun U (c.widening c.ann L) c.ann (QuerySearch.worldMemo (c.widening c.ann L))
      (exists_atOf c.prog (s.sites (c.widening c.ann L) c.ann)).choose ks
      (walkXr (c.widening c.ann L) c.ann c.req L.rows) (walkCI (c.widening c.ann L)) rootPb :=
    {s.univRun places E hS.intake.2.2 ks units .query with}
  have hB := qBounds_holds hS hT he hc
  obtain ⟨hks, hobj⟩ := (entry_request_keys hS hc.2.2).choose_spec
  have hok := s.ledgerOk places E hS.intake.2.2 ks units
    (RoomCount.total_heap_le_H0 (c := c) hSR hC hdet hr hw hi hc hδ hS htot) hS.planned.hroom
    (Lemma.Machine.usizeMax_of hc) (query_runs_le hS hT he hCq) met region counts (hobj _ _)
  have hUR : UnivRootsQ c L e (walkXr (c.widening c.ann L) c.ann c.req L.rows)
      (walkCI (c.widening c.ann L)) rootPb := fun T _ => walkChoice_rootsQ E hS.intake.2.2 T
  have reached := fun T (run : QRun c c.ann L e T) =>
    s.reached_le places E hS.intake.2.2 ks units .query (met T run)
  have objects := robjQ hS hT he hU hUR rfl rfl (entryRouteObjs_card places ..)
  have ask := entry_askCover (nodes := ctx.program.exprs.nodes.val)
    E hS.intake.2.1 hS.intake.2.2 (fun _ _ h => h)
    (QueryDepthW.Rank.answer_good_widening hS _ hT e he)
    (RoomCount.entry_kc_widening hS hT he) (RoomCount.entry_kb_widening hS hT he)
    (fun a => ⟨e.place,.entry,a⟩) met (canonModel_query hS hT he) hU
    (fun _ rt => (RoomCount.run_roots_query hS hT he rt).2.2.2) objects reached
    (reserveMemo_paid base E hS.intake.2.2 met region (fun pre a => asked_prefix pre a))
  have hrun : RunLedger ctx.program.exprs.nodes.val ctx (c.widening c.ann L) c.ann true
      (QRun c c.ann L e) (QAsk c c.ann L e) L.rows U heap1 s.dr (Sited (c.widening c.ann L))
      (QueryAStep.drAS (c.widening c.ann L) (atSize 1 Cr) (atSize 20 Cost)
        (QueryAStep.dxOf (c.widening c.ann L) Cr Cost Db) Ck)
      (helperCost (givenCharge w M)) (helperCost (elementCharge M)) (helperCost (keyCharge w))
      (helperCost (nd w)) (helperCost endCharge) (helperCost (findCharge M))
      (starts := CallerAsk (c.widening c.ann L) e.place) :=
    { walk := fun _ _ _ mem => classWalk_objects E hS.intake.2.2 hU mem
      ask := ask
      run := fun t a p rt ha hd => by
        have mem : p ∈ queryRuns hS hT he := Finset.mem_filter.mpr
          ⟨(askOk_query' hS hT he).inD t p rt (.inr ⟨a,ha,hd⟩),t,a,rt,ha,hd⟩
        have raw := ((asked_query hS hT he).1 t (met t rt) a ha).2
        have roots : GivenRoots U t p := by
          intro n last pos k pre
          have memRoot := qRun_done_root_walkXr hS hT he rt ha hd n last pos
          exact hU.root memRoot ((RoomCount.rootObjs_cover _).2.1 k pre)
        exact ⟨le_rfl,roots,entry_helpers ((query_helpers hS hT he).run t a p rt ha hd),le_rfl,
          (s.computedSite E (met t rt) raw hd (queryRuns_frame hS hT he mem).1).mpr mem⟩
      startSlot := fun t p run ask => (ask.2 run).funds E (fun _ r => (run_query hS hT he r).1)
        (QueryDepthW.Rank.answer_good_widening hS _ hT e he) (entry_region_widening hS hT he) run schedule
      ok := hok
      step := QueryAStep.ownStepSpecG_of (entry_dx (c.widening c.ann L) Cr Cost Db)
        (aStepCtx_widening F c.ann L) hS.planned.hroom hok.h64 stat
        (by
          rw [← entry_dx (c.widening c.ann L) Cr Cost Db]
          exact abstractStepSpecG_queryDx F hS.planned.hroom hok.h64 stat
            (by rw [entry_dx]; exact QueryAStep.ew_loop hS.planned.hroom hok.h64))
      tables := fun _ T hR => hU.tabCover (qRun_table_walkXr hS hT he hR)
      reached := reached
      og := ogQ hS hU hks (exists_atOf c.prog (s.sites (c.widening c.ann L) c.ann)).choose_spec
        (s.siteFacts _ _)
      robj := objects }
  have currentCounts : VisitCounts ctx (c.widening c.ann L) true e.place c.prog c.ann L.rows :=
    fun _ current => queryEntryCounts (ctx := ctx) hS hc.2.2 hT he current
  obtain ⟨⟨⟨gn, gk⟩, heap2⟩, hq, hpost⟩ := spec_imp_exists (query_entry_spec hS hT he F hr1.2.2
    hw1.2.2.2.1 hwf hcs1 hm hp hL.2.1 hLr.2 hB.keysQ hU hrun
    (globLedgerRun_prefix E
      (QueryDepthW.Rank.answer_good_widening hS _ hT e he) (entry_region_widening hS hT he)
      (fun _ r => (run_query hS hT he r).1) F.wfProg.1 currentCounts counts
      schedule (globLedgerRun_holds E (r := c.req) (fun _ _ h => h) hS.intake.2.2
      (F.wctx hS _) F.wfProg F.ann F.wfAnn rfl (fun _ => worldCheck_reach hS) hc.2.1
      hS.planned.hhnf ⟨rfl, rfl, rfl⟩ hrun.ok.h64 hS.planned.hroom
      hU le_rfl (QueryDepthW.Rank.answer_good_widening hS _ hT e he) (entry_region_widening hS hT he)
      (fun _ hG => RoomCount.canon_widening_exact hS hT he
        (firstMet_choice E (goodMet_roots hG)) (fun _ _ h => h))
      (fun T hT' => (RoomCount.run_roots_query hS hT he hT').2.2.2)
      (fun T hT' => robjQ hS hT he hU hUR rfl rfl (entryRouteObjs_card places ..) T hT') (hrun.tables rfl)
      (fun _ current => (run_query hS hT he current).1)
      currentCounts))
    (fun T σ hR ⟨ρ, ha, hd⟩ _ inside => placeCover_of
      (hU.relCover (routeSite_of_slot hS hT he schedule hR (.inr ⟨ρ,ha,hd⟩) hR inside)
        (qRun_done_root_walkXr hS hT he hR ha hd)) (by
        rintro b inner read ⟨own,t,ok,slot⟩
        have asked := read_asked ha hd (Record.mayReadOwn_mayRead own)
        have inSites := routeSite_of_slot hS hT he schedule hR (.inl asked) ok slot
        exact entry_readsCover hS hT he s ks units hR ha hd b inner read ⟨own,inSites⟩))
    (routeCover_zero U [] e.place) currentCounts
    (fun _ r => queryRecordCounts hS hc.2.2 hT he r (fun _ _ h => h)) rfl)
  exact ⟨gn, gk, heap2, hq, hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1⟩

/-- **`query` refines `Needed` and `Known`**. -/
theorem queryRefinesSized (hSR : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) :
  ∀ (ctx : eval.context.Ctx) (heap heap1 : eval.heap.Heap) (c : Ctx) (L : Limits)
    (rl : plan.reports.Limits) (memo : eval.outcome.Memo) (es : List Entry)
    (place : eval.outcome.Place) (π : Place),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → c.δ = δRust →
    Setup c c.ann L → LimitsRep rl L → L.Representable →
    eval.total ctx heap = .ok (memo, heap1) → WfHeap ctx.program.exprs.nodes.val heap1 →
    MemoRep c ctx.program.exprs.nodes.val heap1 memo es →
    PlaceRep ctx.program.exprs.nodes.val heap1 place π → HasEntry es π →
    ∃ gn gk heap2, eval.query ctx heap1 memo place rl.rows = .ok ((gn, gk), heap2) ∧
      (∀ k, Needed c c.ann L π k ↔ (decodeGraph gn).Spells k) ∧
      (∀ k, Known c c.ann L π k ↔ (decodeGraph gk).Spells k) ∧
      GraphSizes c c.ann L π (decodeGraph gn) (decodeGraph gk) := by
  intro ctx heap heap1 c L rl memo es place π hr hw hi hc hδ hS hL hLr htot hwf hm hp hπ
  obtain ⟨gn,gk,heap2,run,hn,hk,sizes,-⟩ := queryWithBytes hSR hC hdet ctx heap heap1 c L rl
    memo es place π hr hw hi hc hδ hS hL hLr htot hwf hm hp hπ
  exact ⟨gn,gk,heap2,run,hn,hk,sizes⟩

theorem queryRefines (hSR : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    : QueryRefines := by
  intro ctx heap heap1 c L rl memo es place π hr hw hi hc hδ hS hL hLr htot hwf hm hp hπ
  obtain ⟨gn, gk, heap2, hq, hn, hk, -⟩ := queryRefinesSized hSR hC hdet ctx heap heap1 c L rl
    memo es place π hr hw hi hc hδ hS hL hLr htot hwf hm hp hπ
  exact ⟨gn, gk, heap2, hq, hn, hk⟩

/-- The accepting state and the key buffer of the same execution that decides Must. -/
def MustWithBytes : Prop :=
  ∀ (ctx : eval.context.Ctx) (heap heap1 : eval.heap.Heap) (c : Ctx) (L : Limits)
    (rl : plan.reports.Limits) (memo : eval.outcome.Memo) (es : List Entry)
    (place : eval.outcome.Place) (π : Place),
    CtxRep ctx heap c → WfCtx ctx heap → InitialHeap heap → c.Representable → c.δ = δRust →
    Setup c c.ann L → LimitsRep rl L → L.Representable →
    eval.total ctx heap = .ok (memo, heap1) → WfHeap ctx.program.exprs.nodes.val heap1 →
    MemoRep c ctx.program.exprs.nodes.val heap1 memo es →
    PlaceRep ctx.program.exprs.nodes.val heap1 place π → HasEntry es π →
    ∃ mk heap2, eval.must ctx heap1 memo place rl.rows = .ok (mk, heap2) ∧
      Lemma.Machine.MustBuffers (mustCtx ctx) heap1 place rl.rows mk heap2 ∧
      match mk with
      | .All => ∀ k, Must c c.ann L π k
      | .Keys ks =>
        (∃ xs, List.Forall₂ (fun i k => PathRep heap2 i.val k) ks.val xs) ∧
        ∀ xs, List.Forall₂ (fun i k => PathRep heap2 i.val k) ks.val xs →
          ∀ k, Must c c.ann L π k ↔ k ∈ xs

theorem mustWithBytes (hSR : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) :
    MustWithBytes := by
  intro ctx heap heap1 c L rl memo es place π hr hw hi hc hδ hS hL hLr htot hwf hm hp hπ
  obtain ⟨e, he, rfl⟩ := hπ
  obtain ⟨hT, hr1, hw1, hcs1⟩ := total_facts hSR hC hdet hr hw hi hc hδ hS htot hm
  obtain ⟨-, ⟨otherCr, otherCost, hCm, hM⟩⟩ :=
    qPremises_holds ctx heap heap1 c L rl memo es place e hS hT he hr hw hi hc hδ hL hLr htot hwf hm hp
  let w := c.accepting c.ann L
  let Cr := foldCr (listCr (immediateCr (nameBinderCr (givenCr w (projectCr (pairCr (unitCr otherCr)))))))
  let Cost := foldCost (listCost w (immediateCost (nameBinderCost (givenCost (projectCost (pairCost w (unitCost otherCost)))))))
  let M := mustLengths c c.ann L
  let Ck := QueryAStep.keyedCost w
  let Db := QueryAStep.ewDb w
  let s : EntrySets := ⟨mustRuns hS hT he,producerDr w M Cr Cost Ck Db⟩
  have F := ctxFacts_of hr1 hw1 hc hδ
  have E := env_accepting hS
  have stat := entry_static E (key_static E (fold_static E
    (list_static (QueryDepthW.Family.famW_accepting hS) (immediate_static E.hyp (nameBinder_static E.hyp (given_static E.hyp (project_static E.hyp
      (pair_static (QueryDepthW.Family.famW_accepting hS) (unit_static E.hyp hM.stat)))))))))
  let places : Finset Place := ∅
  have counts := fun t (r : MRun c c.ann L e t) => mustRecordCounts hS hT he r (fun _ _ h => h)
  have units := unitBudget_must c c.ann L
  let base := s.universe places E hS.intake.2.2 [] units .must
  have met := fun t (run : MRun c c.ann L e t) => (run_must hS hT he run).1
  have region := swap_region_must hS hT he
  let funded := reserveMemo base E hS.intake.2.2 met region
  let U := reserveSlots funded counts
  have schedule := reserveSlots_schedule funded counts
  have hU : UnivRun U (c.accepting c.ann L) c.ann (QuerySearch.worldMemo (c.accepting c.ann L))
      (exists_atOf c.prog (s.sites (c.accepting c.ann L) c.ann)).choose []
      (walkXr (c.accepting c.ann L) c.ann c.req L.rows) (walkCI (c.accepting c.ann L)) rootPb :=
    {s.univRun places E hS.intake.2.2 [] units .must with}
  have hB := qBounds_holds hS hT he hc
  have hok := s.ledgerOk places E hS.intake.2.2 [] units
    (RoomCount.total_heap_le_H0 (c := c) hSR hC hdet hr hw hi hc hδ hS htot) hS.planned.hroom
    (Lemma.Machine.usizeMax_of hc) (must_runs_le hS hT he hCm) met region counts (by simp [RoomCount.Sreq])
  have reached := fun T (run : MRun c c.ann L e T) =>
    s.reached_le places E hS.intake.2.2 [] units .must (met T run)
  have objects : ∀ t, MRun c c.ann L e t → (U.robj t).card ≤
      objectRoom c.prog c.ann L.rows := by
    intro T hR
    obtain ⟨hX, hs, hrows, hCI, hpb⟩ := walkChoice_rootsQ E hS.intake.2.2 T
    refine hU.robj_card E (r := c.req) (fun _ _ h => nomatch h) hS.intake.2.2
      (run_must hS hT he hR).1 hX hs hrows hCI hpb ?_ (Nat.zero_le _)
    exact RoomCount.givenRelCount_wayM (w' := c.widening c.ann L) E
      (fun k hk => RoomCount.req_noZero hS k hk) (Ps := ∅) (by simp) hX hs hrows
  have ask := entry_askCover (nodes := ctx.program.exprs.nodes.val)
    E hS.intake.2.1 hS.intake.2.2 (fun _ _ h => nomatch h)
    (QueryDepthW.Rank.answer_good_accepting hS _ hT e he)
    (RoomCount.entry_kc_accepting hS hT he) (RoomCount.entry_kb_accepting hS hT he)
    (fun a => a) met (canonModel_must hS hT he) hU
    (fun _ rt => (RoomCount.run_roots_must hS hT he rt).2.2.2) objects reached
    (reserveMemo_paid base E hS.intake.2.2 met region (fun pre a => QueryWorld.askedM_prefix pre a))
  have hrun : RunLedger ctx.program.exprs.nodes.val (mustCtx ctx) (c.accepting c.ann L) c.ann false
      (MRun c c.ann L e) (MAsk c c.ann L e) L.rows U heap1 s.dr (Sited (c.accepting c.ann L))
      (QueryAStep.drAS (c.accepting c.ann L) (atSize 1 Cr) (atSize 20 Cost) (QueryAStep.dxOf (c.accepting c.ann L) Cr Cost Db)
        Ck)
      (helperCost (givenCharge w M)) (helperCost (elementCharge M)) (helperCost (keyCharge w))
      (helperCost (nd w)) (helperCost endCharge) (helperCost (findCharge M))
      (starts := fun T => AskedMust (c.accepting c.ann L) T e.place) :=
    { walk := fun _ _ _ mem => classWalk_objects E hS.intake.2.2 hU mem
      ask := ask
      run := fun t a p rt ha hd => by
        have mem : p ∈ mustRuns hS hT he := Finset.mem_filter.mpr
          ⟨(askOk_must' hS hT he).inD t p rt (.inr ⟨a,ha,hd⟩),t,a,rt,ha,hd⟩
        have raw := ((asked_must hS hT he).1 t (met t rt) a ha).2
        have roots : GivenRoots U t p := by
          intro n last pos k pre
          have memRoot := done_root_walkXr E hS.intake.2.2 (met t rt)
            (RoomCount.run_paths_must hS hT he rt) raw hd n last pos
          exact hU.root memRoot ((RoomCount.rootObjs_cover _).2.1 k pre)
        exact ⟨le_rfl,roots,entry_helpers ((must_helpers hS hT he).run t a p rt ha hd),le_rfl,
          (s.computedSite E (met t rt) raw hd (mustRuns_frame hS hT he mem).1).mpr mem⟩
      startSlot := fun t p run ask => (OrdinaryCaller.must ask).funds E (fun _ r => (run_must hS hT he r).1)
        (QueryDepthW.Rank.answer_good_accepting hS _ hT e he) (entry_region_accepting hS hT he) run schedule
      ok := hok
      step := QueryAStep.ownStepSpecG_of (entry_dx (c.accepting c.ann L) Cr Cost Db)
        (aStepCtx_accepting F c.ann L) hS.planned.hroom hok.h64 stat
        (by
          rw [← entry_dx (c.accepting c.ann L) Cr Cost Db]
          exact abstractStepSpecG_mustDx (ctx := ctx) F hS.planned.hroom hok.h64 stat
            (by rw [entry_dx]; exact QueryAStep.ew_loop hS.planned.hroom hok.h64))
      tables := fun h => nomatch h
      reached := reached
      og := fun π _ x hx => by
        obtain ⟨k, a, ha⟩ := givenAt_of_mem hx
        rw [givenOg_of_givenAt (w := c.accepting c.ann L) ha] at hx
        change x ∈ ([] : List SObj) at hx
        cases hx
      robj := objects }
  obtain ⟨⟨mk, heap2⟩, hq, hpost⟩ := spec_imp_exists (must_top_spec hS hT he F hwf hcs1 hm hp
    hL.2.1 hLr.2 hB.keysM hB.len hrun (mustRoom_of (by rw [Lemma.Machine.usizeMax_of hc]; decide)))
  exact ⟨mk, heap2, hq, hpost.1 hS.planned.hroom, hpost.2⟩

/-- **`must` refines `Must`**. -/
theorem mustRefines (hSR : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    : MustRefines := by
  intro ctx heap heap1 c L rl memo es place π hr hw hi hc hδ hS hL hLr htot hwf hm hp hπ
  obtain ⟨mk,heap2,run,-,post⟩ := mustWithBytes hSR hC hdet ctx heap heap1 c L rl
    memo es place π hr hw hi hc hδ hS hL hLr htot hwf hm hp hπ
  exact ⟨mk,heap2,run,post⟩

end Lemma.Link.QueryTop
