module
public import Proofs.Machine.BytesClosure
public import Proofs.Query.RoomLedgerEntryPrefix
public import Proofs.Query.RoomCountRun
public import Proofs.Query.RoomCountCntVisitReadsAll
public import Proofs.Query.QueryClose
public import Proofs.Query.GraphSize
public import Proofs.Query.QueryDepth
public import Proofs.Query.RustGraphNeeded
public import Proofs.Query.RustGraphKnownTW
public import Proofs.Machine.Reps
public import Proofs.Query.RoomLedgerStart

/-! Part C11 of goal 5: **`eval::query` at the place of an entry of an answer of `total`**
(`query_entry_spec`): `Memo::index_of` finds the entry, `depth_limit` is the bound of the program,
`World::new` is the world of `query`, `close` of the kind `Pending` gives the closure of `Needed`
(`close_entry`, `needed_graph_closed`, `closed_needed`), and `close` of the kind `Reaches` on the
world after it gives the closure of `Known` (`close_entry`, `known_graph_closed`), in the ledger
(rd-run-20).
Both graphs derive suffix and first-edge room from the terminal machine and intake. Known also
charges the distinct supplied paths and walked members. The ledger holds at
the new world on the heap after `total`, the base heap of the ledger (`lg_new`, rd-run-21).
Both closures derive their loop counts from their current states (`closeCountsL_query`). -/

@[expose] public section

open Classical

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryTop

open Lemma.Link Lemma.Link.TableSpec Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand Lemma.Ir.Closure
  Lemma.Link.QueryTable Lemma.Link.QueryCanon Lemma.Link.QueryWorld Lemma.Link.QueryMust
  Lemma.Link.QueryClose Lemma.Link.QueryGraph Lemma.Link.QueryGraphKnown Lemma.Ir.FramesSitedProof
  Lemma.Link.RoomLedger

/-! ## `World::new` -/

/-- **`World::new`**: no place is wanted, and the memo of the renamer and the table `reached` are
empty. -/
theorem world_new_wanted (heap : eval.heap.Heap) (ctx : eval.context.Ctx)
    (kind : eval.query.world.Kind) (rows depth : Usize)
    (hreq : kind = .Accepting → ctx.request.entries.val = []) :
    eval.query.world.World.new ctx kind rows depth ⦃ W =>
      W.wanted.val = [] ∧ W.renamer.memo.entries.val = [] ∧ W.reached.entries.val = [] ⦄ := by
  unfold eval.query.world.World.new
  obtain ⟨t, ht, hte, -⟩ := keyTable_new_ok
  obtain ⟨pt, hpt, -⟩ := spec_imp_exists (placeTable_new_spec [] heap)
  obtain ⟨rn, hrn, -, hrnm⟩ := spec_imp_exists (renamer_new_spec [] heap)
  obtain ⟨dt, hdt, -⟩ := spec_imp_exists (depthTable_new_spec [] heap)
  have hreq' : ∀ (f : eval.request.Request → Result eval.query.world.World),
      (do
        let b ← eval.query.world.Kind.Insts.CoreCmpPartialEqKind.eq kind
            eval.query.world.Kind.Accepting
        let r ← if b then do
            let b1 ← alloc.vec.Vec.is_empty ctx.request.entries
            massert b1
            ok ctx.request
          else ok ctx.request
        f r) = f ctx.request := by
    intro f
    rw [kind_eq_spec, bind_ok]
    cases kind with
    | Widening => simp
    | Accepting =>
      have he := hreq rfl
      simp [alloc.vec.Vec.is_empty, he, massert]
  rw [hreq', hpt, bind_ok, ht, bind_ok, hrn, bind_ok, hdt, bind_ok, spec_ok]
  exact ⟨rfl, hrnm, hte⟩

/-! ## The labels of the `given`s of a closure -/

/-- **The label of every `given` of a closure is a name**: it is the label of the expression of a
place of the table of the world (`GivenOf`, `GivenRep`), which stands for a node of the program
(`ExprRep`, `NatRep`). The premise `hlab` of `needed_graph_closed` and `known_graph_closed`. -/
theorem label_of_closed {nodes : List ir.program.Node} {vals : List eval.request.ReqVal}
    {heap : eval.heap.Heap} {W : eval.query.world.World} {w : World} {wid : Bool} {ps : List Place}
    {T : List Key} {cl : eval.query.machine.Closed} {a : AClosed} {π₀ : Place} {kind : ClosureKind}
    (hW : WorldRep nodes heap W w wid ps T) (hrep : ClosedRep vals heap ps cl a)
    (hcl : ClosedSem w a π₀ kind) : ∀ g ∈ a.givens, g.label < nameLimit := by
  intro g hg
  obtain ⟨_, _, hc⟩ := hcl
  obtain ⟨Φ, l, fb, hpl, -, -, hlab, -⟩ := (hc.givens g).mp hg
  obtain ⟨x, -, hx⟩ := forall₂_exists_left hrep.givens hg
  obtain ⟨p, -, hpr⟩ := Lists.forall₂_getElem?_right hW.table.1 hx.2.1
  have he := hpr.2
  rw [hpl] at he
  rw [hlab]
  cases he with
  | givenNone _ hl => exact hl.2
  | givenSome _ hl _ => exact hl.2

variable {c : Ctx} {A : Annotations} {L : Limits} {es : List Entry} {e : Entry}

/-! ## `eval::query` at an entry -/

/-- **`eval::query` at the place of an entry of an answer of `total`**: the two graphs spell exactly
the keys of `Needed` and of `Known` at the place. Premises: the facts of the context (`CtxFacts`),
the heap after `total` (the request, well formed, small), the memo of the answer, the place of the
entry, the rows of the limits; the keys of the forced instances (`KeyFit`); the ledger of the run
(`RunLedger`, `GlobLedgerRun`, the covers `PlaceCover` and `RouteCover`), whose base heap is the heap
after `total`, with `N = L.rows` (so the planner's `queryRoom ≤ roomCap` bounds the rooms of
`close`, `closeRoomL_of`). -/
theorem query_entry_spec (hS : Setup c A L) (hT : TotalLaw c (c.prog.bound A L.rows) es)
    (he : e ∈ es) {ctx : eval.context.Ctx} (F : CtxFacts ctx c) {heap : eval.heap.Heap}
    (hreq : RequestRep heap ctx.request c.req) (hwr : WfRequest heap ctx.request)
    (hw : WfHeap ctx.program.exprs.nodes.val heap) (hcs : CellsSmall heap)
    {memo : eval.outcome.Memo} (hm : MemoRep c ctx.program.exprs.nodes.val heap memo es)
    {place : eval.outcome.Place} (hp : PlaceRep ctx.program.exprs.nodes.val heap place e.place)
    {rows : Usize} (hrows : rows.val = L.rows) (hrl : L.rows < nameLimit)
    {Kk : Nat} (hKF : KeyFit (c.widening A L) A Kk) {N : Nat} {U : Univ}
    {Dr : Place → Nat} {Wk : Key → Prop}
    {Da Kg Kel Dk Dm De Df : Place → Nat}
    {M atOf ks Xr CI pb} (hU : UnivRun U (c.widening A L) A M atOf ks Xr CI pb)
    (R : RunLedger ctx.program.exprs.nodes.val ctx (c.widening A L) A true (QRun c A L e)
      (QAsk c A L e) N U heap Dr Wk Da Kg Kel Dk Dm De Df
      (starts := CallerAsk (c.widening A L) e.place))
    (hGL : QueryClose.GlobLedgerPrefix ctx.program.exprs.nodes.val (lΛ (c.widening A L) A N U heap Dr) ctx
      (c.widening A L) A true e.place)
    (hUC : ∀ T σ, QRun c A L e T → (∃ ρ, Asked (c.widening A L) T e.place ρ ∧
      Done (c.widening A L) T ρ σ) → HoldF (Region (c.widening A L)) σ.frame →
      σ ∈ U.slots T → PlaceCover U (c.widening A L) (QRun c A L e) T σ
        (fun read => MayReadOwn (c.widening A L) σ read ∧ ∃ t, QRun c A L e t ∧ read ∈ U.slots t))
    (hU0 : RouteCover U [] 0 e.place)
    (counts : VisitCounts ctx (c.widening A L) true e.place c.prog A N)
    (inverseCounts : ∀ t, QRun c A L e t →
      RoomCount.PlaceCounts .query (c.widening A L) (firstMet (c.widening A L) t) e.place
        (ChargeableRecord (c.widening A L) A) c.prog A N)
    (hNr : N = L.rows) :
    eval.query ctx heap memo place rows ⦃ r =>
      (∀ k, Needed c A L e.place k ↔ (decodeGraph r.1.1).Spells k) ∧
      (∀ k, Known c A L e.place k ↔ (decodeGraph r.1.2).Spells k) ∧
      GraphSizes c A L e.place (decodeGraph r.1.1) (decodeGraph r.1.2) ∧
      Lemma.Machine.QueryBuffers ctx heap place rows r.1.1 r.1.2 r.2 ∧
      ∃ W0 depth cl1 W1 heap1 ps1 T1 cl2 W2 heap2 ps2 T2,
        eval.query.world.World.new ctx .Widening rows depth = ok W0 ∧
        eval.query.machine.close W0 heap place .Pending = ok (cl1,W1,heap1) ∧
        eval.query.machine.close W1 heap1 place .Reaches = ok (cl2,W2,heap2) ∧
        WorldRep ctx.program.exprs.nodes.val heap1 W1 (c.widening A L) true ps1 T1 ∧
        WorldRep ctx.program.exprs.nodes.val heap2 W2 (c.widening A L) true ps2 T2 ∧
        ps1 <+: ps2 ∧ T1 <+: T2 ∧
        EntryStartCharge ctx (c.widening A L) true e.place (QRun c A L e) W0 heap place ps1 T1 c.prog A N ∧
        OrdinaryBalance ctx (c.widening A L) true e.place .query (QRun c A L e) T1 ps1 ∅ ∧
        OrdinaryBalance ctx (c.widening A L) true e.place .query (QRun c A L e) T2 ps2 ∅ ∧
        PaidGlobalVisits ctx (c.widening A L) true e.place W0 heap place .Pending W1 heap1 cl1 ps1 T1 ∅ ∧
        PaidGlobalVisits ctx (c.widening A L) true e.place W1 heap1 place .Reaches W2 heap2 cl2 ps2 T2 ∅ ∧
        AllocationReady ctx (lΛ (c.widening A L) A N U heap Dr) (c.widening A L) true e.place
          .query (QRun c A L e) W1 heap1 ps1 T1 ∧
        AllocationReady ctx (lΛ (c.widening A L) A N U heap Dr) (c.widening A L) true e.place
          .query (QRun c A L e) W2 heap2 ps2 T2 ⦄ := by
  have hwe : WfExprs ctx.program.exprs.nodes.val := F.wfProg.1
  have hq : (lΛ (c.widening A L) A N U heap Dr).P.queryRoom (lΛ (c.widening A L) A N U heap Dr).A
      (lΛ (c.widening A L) A N U heap Dr).N ≤ Room.roomCap := by
    show c.prog.queryRoom A N ≤ Room.roomCap
    rw [hNr]; exact hS.planned.hroom
  have hReads : ∀ σ, FinishedVisitReads ctx.program.exprs.nodes.val
      (lΛ (c.widening A L) A N U heap Dr) ctx (c.widening A L) true e.place σ
      (Room.rrmax c.prog A N) := by
    subst N
    exact finishedVisitReads_query hS hT he
  -- index_of
  obtain ⟨o, ho, hop⟩ := spec_imp_exists (Lemma.Machine.index_of_spec hwe hw hm hp)
  obtain ⟨i0, rfl⟩ : ∃ i0, o = some i0 := by
    cases o with
    | none => exact absurd (hop.1.mp rfl e he) (fun h => h rfl)
    | some i0 => exact ⟨i0, rfl⟩
  -- depth_limit
  have hin : PlanInputs ctx.program ctx.annotations c.prog A := by
    obtain rfl := hS.ann
    exact ⟨F.prog, F.wfProg, F.ann, F.wfAnn, F.repr.1, F.repr.2.1⟩
  obtain ⟨depth, hd, hdv⟩ := spec_imp_exists (depth_limit_spec hin rows (hrows ▸ hrl)
    (hrows ▸ hS.planned.hlimit))
  have depthSpace := Lemma.Machine.GlobalBytes.entryDepthBuffers hin (hrows ▸ hrl)
    (hrows ▸ hS.planned.hlimit) hd hdv
  -- World::new
  have hwn := world_new_spec ctx.program.exprs.nodes.val heap (c.widening A L) true ctx .Widening rows
    depth (by simp) (by intro h; cases h) hrows (by rw [hdv, hrows]; rfl)
  obtain ⟨W0, hW0e, ⟨hW0, hW0c, -, -, -, -⟩, hwant, hmemo, hreach⟩ := spec_imp_exists
    (WP.spec_and hwn (world_new_wanted heap ctx .Widening rows depth (by intro h; cases h)))
  have hC0 : MWorldL ctx.program.exprs.nodes.val (lΛ (c.widening A L) A N U heap Dr) ctx
      (c.widening A L) true (QRun c A L e) W0 heap [] [] :=
    ⟨⟨hW0c, hreq, hwr, hw, hcs, hW0, .nil, fun i h => by
      have := hW0.waitingLen
      simp only [List.length_nil, List.length_eq_zero_iff] at this
      rw [this] at h
      simp at h, hwant⟩, lg_new hW0 hmemo hreach rfl R.ok (R.robj [] .nil) (R.reached [] .nil), R.ok⟩
  have hlen : ∀ T, QRun c A L e T → T.length ≤ Room.Sw c.prog A N := by
    intro T hrun
    rw [hNr]
    exact (RoomCount.run_roots_query hS hT he hrun).2.2.2
  -- close Pending
  obtain ⟨⟨cl1, W1, heap1⟩, hc1, ps1, T1, a1, hst1, hw1, hrep1, hsem1, start1, visit1, M1, inv1⟩ :=
    spec_imp_exists (close_entry hS hT he F hKF hU R hGL hUC (k := .Pending) (kind := .pending)
      trivial hC0 hU0 hp counts OrdinaryBalance.empty
      (closeRoomL_of R.ok.h64 hq hlen hReads
        (fun hI => hNr.symm ▸ closeInvL_entries hS hT he hI)
        (closeCountsL_query hS hT he hNr)))
  have h64 := R.ok.h64
  have met := fun t (run : QRun c A L e t) => (run_query hS hT he run).1
  have good : GoodP (c.widening A L) A e.place := QueryDepthW.Rank.answer_good_widening hS _ hT e he
  have region := entry_region_widening hS hT he
  obtain ⟨pending,pendingGlobals⟩ := visit1.complete rfl (env_widening hS) met good region OrdinaryBalance.empty
  have ready1 := allocation_ready hst1.state hst1.ok (physicalLedger_of_step hst1.stateL)
    pending hwe (env_widening hS) met good region
    (counts _ hst1.state.run) (inverseCounts _ hst1.state.run)
  have terminal1 := (terminal_graph_room hS hT he hNr counts ready1 hst1 inv1).1
  have hpartsN := terminal_needed_capacity hS hT he F.repr inv1
    hsem1 terminal1 h64
  -- needed_graph
  obtain ⟨gn, hgn, builtN, ⟨endNode, sizeN⟩, -, hspN⟩ := spec_imp_exists (needed_graph_closed_build hw1 hrep1 hsem1
    (label_of_closed hst1.state.rep hrep1 hsem1) hpartsN)
  -- close Reaches
  have hp1 : PlaceRep ctx.program.exprs.nodes.val heap1 place e.place :=
    placeRep_mono (nodesMono_refl _) hst1.ext hp
  obtain ⟨⟨cl2, W2, heap2⟩, hc2, ps2, T2, a2, hst2, hw2, hrep2, hsem2, -, visit2, M2end, inv2⟩ :=
    spec_imp_exists (close_entry hS hT he F hKF hU R hGL hUC (k := .Reaches) (kind := .reaches)
      trivial inv1.world
      (hU0.mono (List.nil_prefix)) hp1 counts pending
      (closeRoomL_of R.ok.h64 hq hlen hReads
        (fun hI => hNr.symm ▸ closeInvL_entries hS hT he hI)
        (closeCountsL_query hS hT he hNr)))
  obtain ⟨reaches,reachesGlobals⟩ := visit2.complete rfl (env_widening hS) met good region pending
  have ready2 := allocation_ready hst2.state hst2.ok (physicalLedger_of_step hst2.stateL)
    reaches hwe (env_widening hS) met good region
    (counts _ hst2.state.run) (inverseCounts _ hst2.state.run)
  obtain ⟨terminal2, cells2, nodeCap⟩ := terminal_graph_room hS hT he hNr counts ready2 hst2 inv2
  have hroomK := terminal_known_capacity hS hT he F.repr inv2
    hsem2 terminal2 nodeCap h64
  change heap2.cells.val.length ≤ 2 ^ 61 at cells2
  have held : OwnKeysHeld heap2 a2 := by
    obtain ⟨t, et, core⟩ := hsem2
    intro g hg
    obtain ⟨Φ, l, fb, placeEq, -, arg, labelEq, -, -, pathEq, -⟩ := (core.givens g).mp hg
    have gh := inv2.held g hg
    rw [placeEq] at gh
    obtain ⟨normalized, raw⟩ := gh l fb rfl arg
    dsimp only at raw normalized
    simp only [ownKey, labelEq, ← List.append_assoc, ← pathEq]
    exact ⟨raw, by simpa [Demand.zeroToOne] using normalized⟩
  -- known_graph
  have M2 := hst2.state
  have hCE : CEnv ctx.program.exprs.nodes.val W2 (c.widening A L) L heap2 ps2 := by
    have hset : Setup (c.widening A L).ctx (c.widening A L).ctx.ann L := by
      obtain rfl := hS.ann; exact hS
    refine ⟨F.repr, F.δ, hset, ?_, ?_, hw2, ?_, M2.rep.table, M2.rep.kind.mpr rfl, ?_⟩
    · rw [M2.hctx]; exact F.wctx hS _
    · rw [M2.hctx]; exact ⟨F.ann, F.wfProg, F.wfAnn, M2.wfReq, rfl⟩
    · rw [M2.hctx]; exact M2.req
    · rw [M2.rep.rowsLimit]; rfl
  have hrep2' : ClosedRep W2.ctx.request.values.val heap2 ps2 cl2 a2 := by
    rw [M2.hctx]; exact hrep2
  obtain ⟨⟨gk, W3, heap3⟩, hgk, builtK, sameW, hext3, hw3, hle3, sizeK, -, hspK⟩ :=
    spec_imp_exists (known_graph_closed_build hS hT he
    hsem2 hCE held hrep2' (label_of_closed M2.rep hrep2 hsem2) hroomK (by omega))
  rw [hS.ann] at sizeK
  have bytes1 := Lemma.Machine.closureBytes hS hT he hwe F.repr inv1 hq
  have bytes2 := Lemma.Machine.closureBytes hS hT he hwe F.repr inv2 hq
  have pendingGraph := Lemma.Machine.graphStart hS hT he h64 inv1 hsem1 hrep1
    (label_of_closed hst1.state.rep hrep1 hsem1)
  have reachesGraph := Lemma.Machine.graphStart hS hT he h64 inv2 hsem2 hrep2
    (label_of_closed hst2.state.rep hrep2 hsem2)
  have preN := Lemma.Machine.needPrefixes (Lemma.Machine.needCount hS hT he inv1 hsem1 F.repr)
  have storageN := Lemma.Machine.neededStorage h64 pendingGraph.1 hw1 bytes1.1.buffers.heap preN builtN
  have capK : Lemma.Machine.KnownCount W2 (c.widening A L) L a2 := by
    unfold Lemma.Machine.KnownCount
    rw [tw_eq hCE]
    exact Lemma.Machine.knownCount hS hT he inv2 hsem2 F.repr
  have limits : Lemma.Machine.ConsultLimits c L a2 := by
    refine ⟨fun active => ?_,fun k hk => Lemma.Machine.emittedLength hS hT he inv2 hsem2 hk⟩
    rw [hS.ann]
    exact (graphUnitLimits hS.planned (terminal_walk_amount hS hT he inv2 hsem2 active)).1
  have storageK := Lemma.Machine.knownStorage h64 reachesGraph.1 hCE hrep2' M2.small
    (Lemma.Machine.VecFits.mono (Lemma.Machine.ledgerIndexFits hq)
      (Lemma.Machine.world_counts hst2.stateL).1 le_rfl) limits capK builtK
  have eqCells := hext3.1.eq_of_length (Nat.le_antisymm hext3.1.length_le hle3)
  have small3 : CellsSmall heap3 := by
    unfold CellsSmall
    rw [← eqCells]
    exact M2.small
  have last := Lemma.Machine.prefixBytes hw3 small3
    (Lemma.Machine.VecFits.mono (Lemma.Machine.ledgerIndexFits hq)
      (hle3.trans (Lemma.Machine.world_counts hst2.stateL).1) le_rfl)
  obtain ⟨freshMemo,canonStart⟩ := Lemma.Machine.GlobalBytes.memoNewWithCanon h64 hW0e
  have pendingSpace := Lemma.Machine.GlobalBytes.retainedPass h64 freshMemo
    (Lemma.Machine.GlobalBytes.passStorage h64 hCE M2.hctx rfl pendingGlobals)
  have reachesSpace := Lemma.Machine.GlobalBytes.retainedPass h64 pendingSpace.2.1
    (Lemma.Machine.GlobalBytes.passStorage h64 hCE M2.hctx rfl reachesGlobals)
  have pendingPrivate := Lemma.Machine.GlobalBytes.privatePass h64 pendingSpace
  have reachesPrivate := Lemma.Machine.GlobalBytes.privatePass h64 reachesSpace
  have pendingHistory := Lemma.Machine.GlobalBytes.passHistory h64 canonStart.history
    (.empty hW0.table.2.2.1) bytes1.1.records (bytes1.2.2 _ hrep1).limits pendingPrivate
  have reachesHistory := Lemma.Machine.GlobalBytes.passHistory h64 pendingHistory.finish
    pendingHistory.finalSlots bytes2.1.records (bytes2.2.2 _ hrep2).limits reachesPrivate
  have privateCalls : Lemma.Machine.GlobalBytes.PrivateCalls ctx.program.exprs.nodes.val (c.widening A L) heap L.rows := by
    obtain rfl := hS.ann
    apply Lemma.Machine.GlobalBytes.privateCalls h64 (env_widening hS) hwe hS.planned.hroom
    rw [← hNr]
    exact R.ok.walkRoom
  have keyCalls : Lemma.Machine.GlobalBytes.KeyCalls ctx (c.widening A L) heap L := by
    obtain rfl := hS.ann
    apply Lemma.Machine.GlobalBytes.keyCalls h64 (env_widening hS) hwe (F.wctx hS _) hS.planned.hroom
    rw [← hNr]
    exact R.ok.walkRoom
  -- the run
  unfold eval.query
  rw [ho, bind_ok]
  dsimp only [core.option.Option.is_none, Option.isNone]
  dsimp only at hgn hc2 hgk
  refine spec_bind (Pₘ := fun _ => True) (by simp [massert]) ?_
  intro _ _
  simp only [hd, hW0e, hc1, hgn, hc2, hgk, bind_ok, uncurry_apply_pair, spec_ok]
  exact ⟨fun k => (closed_needed hS hT he hsem1 k).trans (hspN k).symm, fun k => (hspK k).symm,
    graphSizes_of hS hT he inv1 hsem1 inv2 hsem2 sizeN sizeK,
    ⟨last,depth,W0,cl1,W1,heap1,cl2,W2,heap2,W3,depthSpace,hW0e,hc1,hgn,hc2,hgk,
      bytes1.1,bytes1.2.2 _ hrep1,bytes2.1,bytes2.2.2 _ hrep2,hw1,hw2,hst1.ext,hst2.ext,hext3,
      pendingGraph.1,reachesGraph.1,sameW,c.widening A L,L,ps1,ps2,a1,a2,hrep1,hrep2,
      ⟨e.place,hp,pendingSpace,reachesSpace,
        pendingPrivate,reachesPrivate,pendingHistory,reachesHistory⟩,keyCalls,canonStart,canonStart.history,privateCalls,storageN,storageK⟩,
    W0,depth,cl1,W1,heap1,ps1,T1,cl2,W2,heap2,ps2,T2,hW0e,hc1,hc2,hst1.state.rep,hst2.state.rep,
    hst2.pre,hst2.tpre,start1.emptyCharge (env_widening hS) met good region,
    pending,reaches,pendingGlobals,reachesGlobals,ready1,ready2⟩

end Lemma.Link.QueryTop
