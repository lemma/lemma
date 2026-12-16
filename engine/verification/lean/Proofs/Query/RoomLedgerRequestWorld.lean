module
public import Proofs.Encode.IntakeTop
public import Proofs.Plan.WidthBinders
public import Proofs.Query.SearchRangePlacedAdmission
public import Proofs.StepRefinesAll
public import Proofs.Steps.CursorFinal
public import Proofs.Determinism
public import Proofs.Query.RoomLedgerRequestAggregate
public import Proofs.Query.RoomLedgerRequestSlots

/-! Address space at each compatible prefix of a query or must traversal. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Machine Lemma.Proofs

namespace Lemma.Link.QueryTop

open Lemma.Ir Lemma.Ir.Room Lemma.Ir.Demand Lemma.Link.RoomCount Lemma.Link.QueryWorld
  Lemma.Link.RoomLedger Lemma.Link.RoomQ Lemma.Bytes

/-- All five simultaneous vector lengths and the arithmetic for another recall. -/
def RequestWorldFits (P : Program) (A : Annotations) (N : Nat)
    (heap1 : eval.heap.Heap) (U : Univ) (run : List Key → Prop) : Prop :=
  ∀ {nodes : List ir.program.Node} {heap : eval.heap.Heap} {W : eval.query.world.World}
    {ps : List Place} {T : List Key} {rs : Runs} {G : List SObj},
    run T → LedgerInv nodes P A N (U.current T) heap1 W heap ps T rs G →
    WfHeap nodes heap →
    4 * wlR W heap ps T + 2 ≤ Usize.max ∧
    AddressWidth.w32.fits heap.cells.val.length bCell ∧
    AddressWidth.w32.fits W.renamer.memo.entries.val.length bKeyEntry ∧
    AddressWidth.w32.fits ps.length bRecord ∧
    AddressWidth.w32.fits T.length bClassEdge ∧
    AddressWidth.w32.fits W.reached.entries.val.length bClassEdge

/-- The returned memo describes the total answer and fixes the starting heap for
both dependency traversals. -/
def RequestExecution {c : Ctx} {L : Limits} {cells : Nat}
    (hS : Setup c c.ann L) (repr : c.RequestRepresentable) (hr : c.RequestCostWithin cells)
    (ctx : eval.context.Ctx) (heap : eval.heap.Heap) : Prop :=
    ∃ memo total, eval.total ctx heap = ok (memo,total) ∧ HeapExtends heap total ∧
      WfHeap ctx.program.exprs.nodes.val total ∧ CellsSmall total ∧ QuerySearch.HeapRanges total ∧
      ∃ E, MemoRep c ctx.program.exprs.nodes.val total memo E ∧
        ∃ hT : TotalLaw c (c.prog.bound c.ann L.rows) E,
        ∀ e (he : e ∈ E),
          (∀ sites : Finset Place,
            (∀ p ∈ sites, FrameHold.HoldF (CW (c.widening c.ann L) c.ann) p.frame) →
            RequestWorldFits c.prog c.ann L.rows total (queryRequestUniverse hS repr hr hT he sites)
              (QRun c c.ann L e)) ∧
          RequestWorldFits c.prog c.ann L.rows total (mustRequestUniverse hS hT he)
            (MRun c c.ann L e)

/-- The measured base and the isolated read policy come from one successful admission. -/
theorem admittedRequestWorlds {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {c : Ctx} {L : Limits} (inputs : BudgetInputs rp ra c.prog c.ann)
    (hS : Setup c c.ann L) (repr : c.RequestRepresentable)
    {rows : Usize} (rowsEq : rows.val = L.rows) (rowsFit : rows.val < nameLimit)
    {initial cost : U64} {room : U128}
    (call : plan.query_room_for rp ra rows initial cost true = ok room)
    (admit : room.val ≤ AddressWidth.w32.roomLimit) (hr : c.RequestCostWithin cost.val)
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap)
    (small : CellsSmall heap) (paths : heap.cells.val.length ≤ initial.val) (ranges : QuerySearch.HeapRanges heap)
    (input : StepInput c) (delta : c.δ = δRust) :
    RequestExecution hS repr hr ctx heap := by
  obtain ⟨folds,reg,base,⟨sh,bound,kept,measured,perMember,occ,hb,hk,eq,rfl⟩,
    fields,cap,bills,regions,fit⟩ :=
    admittedIsolatedLedger (c := c) inputs rowsEq rowsFit call admit
  obtain ⟨keyed,steps⟩ := QuerySearch.placedStepWritesIsolated (ctx := ctx) (c := c) (L := L)
    inputs rowsEq rowsFit call admit hr
  obtain ⟨memo,total,run,ext,valid,cs,range,init,_,E,repE,hT⟩ :=
    isolatedTotal inputs hS occ hb hk eq cap hr rep wf small paths ranges input delta
      keyed steps stepRefines stepCursor_proof (determinism c)
  refine ⟨memo,total,run,ext,valid,cs,range,E,repE,hT,?_⟩
  intro e he
  constructor
  · intro sites held nodes current W ps T rs G run ledger valid
    have slots := queryRequestSlots hS hr hT he run bills (queryRequestSchedule hS repr hr hT he sites)
    exact fit ledger valid
      (queryRequestAggregate hS repr hr hT he sites held run fields regions cap init)
      (queryRequestMemoBound hS repr hr hT he sites T) le_rfl
      ((RoomLedger.length_le_card ledger.psNodup ledger.places).trans slots)
  · intro nodes current W ps T rs G run ledger valid
    have slots := mustRequestSlots hS hT he run bills (mustRequestSchedule hS hT he)
    exact fit ledger valid (mustRequestAggregate hS hT he run fields regions cap init)
      (mustRequestMemoBound cost.val hS hT he T) le_rfl
      ((RoomLedger.length_le_card ledger.psNodup ledger.places).trans slots)

/-- Admission on the prepared tables pays for the same path heap that intake
returns and that total evaluation then extends. -/
theorem preparedRequestExecution {d : CtxData} {c : Ctx} {L : Limits}
    (rep : CtxDataRep d c) (enc : c.Encodable) (setup : Setup c c.ann L)
    (nodes : d.program.exprs.nodes.val.length + (Encode.defsPairs d.program.definitions.val).length + 1 ≤
      Usize.max)
    (tables : (d.program.definitions.val.map fun D => D.tables.val.length).sum + 1 ≤ Usize.max)
    (annotations : d.annotations.members.val.length + 1 ≤ Usize.max)
    (stack : 1 + (d.program.exprs.nodes.val.map fun n => (nodeParts n).length).sum ≤ Usize.max)
    (scan : BinderScan.Fits d.program.exprs.nodes.val)
    {rows : Usize} (rowsEq : rows.val = L.rows) (rowsFit : rows.val < nameLimit)
    {initial cost : U64} (paths : d.heap.cells.val.length ≤ initial.val)
    (hr : c.RequestCostWithin cost.val) (delta : c.δ = δRust)
    (initialPaths : ∀ cell ∈ d.heap.cells.val, cell = .PathEnd ∨ ∃ p s, cell = .PathPush p s) :
    ∃ p ctx, eval.context.Prepared.new d.program d.annotations = ok p ∧
      eval.context.Ctx.new p d.request = ok ctx ∧
      ∀ room, plan.query_room_for ctx.program ctx.annotations rows initial cost true = ok room →
        room.val ≤ AddressWidth.w32.roomLimit →
        eval.intake ctx d.heap rows = ok (true,d.heap) ∧
        RequestExecution setup enc.2.2.1 hr ctx d.heap := by
  have room := Encode.preparedRoom_of_counts rep setup.planned.haccepted.hshaped
    setup.planned.hsmall nodes tables annotations stack
  obtain ⟨p,ctx,prep,new,valid,wf⟩ := Encode.new_of_room rep enc.1.2.1 room
  have inputs := (BudgetInputs.of_scan rep enc setup nodes tables annotations stack scan).2 p prep
  refine ⟨p,ctx,prep,new,?_⟩
  intro size call admit
  obtain ⟨b,run,accepts⟩ := Encode.intake_preserves valid wf rowsEq setup.planned
  rw [accepts.mpr setup.intake] at run
  have ctxInputs : BudgetInputs ctx.program ctx.annotations c.prog c.ann := by
    unfold eval.context.Ctx.new at new
    rw [← Result.ok_injective new]
    exact inputs
  obtain ⟨small,ranges⟩ := QuerySearch.pathCellsFit initialPaths
  exact ⟨run, admittedRequestWorlds ctxInputs setup enc.2.2.1 rowsEq rowsFit call admit hr
    valid wf small paths ranges (.of_encodable enc) delta⟩

end Lemma.Link.QueryTop
