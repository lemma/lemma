module
public import Proofs.Bytes.RequestRoom
public import Proofs.Room.IsolatedHeap

@[expose] public section

open Aeneas Aeneas.Std Lemma.Ir Lemma.Ir.Room Lemma.Link Lemma.Link.RoomLedger

namespace Lemma.Bytes

open Lemma.Link.RoomQ

/-- Charge the entire compatible history, including runs reserved for retries
and the union of raw route prefixes from both closure passes. -/
theorem isolatedAggregate {P : Program} {A : Annotations} {N cells base : Nat}
    {U : Univ} {T : List Key} {heap1 : eval.heap.Heap}
    {folds : plan.room.Folds} {reg : plan.room.Regions}
    (fields : RequestFields P A N cells folds)
    (regions : RequestRegions P A N cells reg)
    (cap : (base + (walkHeap P A N folds reg + Hsup P cells + Hureq P A N (cells / 24))) *
      bCell ≤ AddressWidth.w32.roomLimit)
    (initial : heap1.cells.val.length ≤ base)
    (request : U.obj.card ≤ Hsup P cells + Hureq P A N (cells / 24))
    (runs : letI : ReadPolicy P := .request P cells
            (∑ p ∈ U.activeRuns T, U.mult p * U.dr p) + (normObjs (U.activeRuns T)).card ≤
              Cm * (((occs P A N).map fun o => o.runs P A N * o.cells P A N false).sum +
                sized P (P.framesOf A N) * (runsSize P A N * cellsSize P A N)))
    (memo : letI : ReadPolicy P := .request P cells
            (U.memoAt T).card ≤ Hren P A N)
    (routes : letI : ReadPolicy P := .request P cells
              (U.robj T).card ≤ Hpath P A N + Hglob P A N + Hren P A N * Kq P A N) :
    heap1.cells.val.length + (∑ p ∈ U.activeRuns T, U.mult p * U.dr p) +
      (U.memoAt T).card * Bren P A N + U.obj.card + (U.paidObjs T).card ≤
      base + (walkHeap P A N folds reg + Hsup P cells + Hureq P A N (cells / 24)) := by
  classical
  let policy : ReadPolicy P := .request P cells
  have limit : AddressWidth.w32.roomLimit < planCap := by decide
  have exactWalk := fields.walkExact regions (by unfold bCell at cap; omega)
  have union : (U.paidObjs T).card ≤ (U.robj T).card + (normObjs (U.activeRuns T)).card :=
    Finset.card_union_le _ _
  have renames : Hren P A N * (1 + 3 * Kb P (bmax P A N) (rhoMax P A N)) =
      Hren P A N * Bren P A N + Hren P A N * Kq P A N := by
    unfold Bren Kq
    ring
  have charged := Nat.mul_le_mul_right (Bren P A N) memo
  rw [exactWalk, renames]
  omega

theorem ledgerWithinAggregate {P : Program} {A : Annotations} {N base : Nat}
    {nodes : List ir.program.Node} {U : Univ}
    {heap1 heap : eval.heap.Heap} {W : eval.query.world.World}
    {ps : List Place} {T : List Key} {rs : Runs} {G : List SObj}
    (ledger : LedgerInv nodes P A N U heap1 W heap ps T rs G)
    (valid : WfHeap nodes heap)
    (aggregate : heap1.cells.val.length + (∑ p ∈ U.activeRuns T, U.mult p * U.dr p) +
      (U.memoAt T).card * Bren P A N + U.obj.card + (U.paidObjs T).card ≤ base) :
    heap.cells.val.length ≤ base := by
  have charge := runs_le (Dr := U.dr) ledger.runs ledger.runCount (fun _ _ => le_rfl)
  have memo := Nat.mul_le_mul_right (Bren P A N) (ledger_memo_card ledger valid)
  have objs := objs_req_le ledger.objNodup ledger.obj ledger.reqSub (nodes := nodes) (heap := heap)
  have used := ledger.cells
  omega


/-- In an isolated world, count the live slots against this request's
read table. The two root sets share a bound, but both contribute to recall. -/
theorem isolatedLedgerFits {P : Program} {A : Annotations} {N cells : Nat}
    {nodes : List ir.program.Node} {U : Univ}
    {heap1 heap : eval.heap.Heap} {W : eval.query.world.World}
    {ps : List Place} {T : List Key} {rs : Runs} {G : List SObj}
    {folds : plan.room.Folds} {reg : plan.room.Regions}
    (ledger : LedgerInv nodes P A N U heap1 W heap ps T rs G)
    (valid : WfHeap nodes heap)
    (used : AddressWidth.w32.fits heap.cells.val.length bCell)
    (memo : (U.memoAt T).card ≤ reg.hren.val)
    (roots : U.rmax ≤ Sw P A N) (classes : Sw P A N = reg.sw.val)
    (count : ps.length ≤ isolatedPid P A N cells folds)
    (memoFit : reg.hren.val * bKeyEntry ≤ AddressWidth.w32.roomLimit)
    (classFit : reg.sw.val * bClassEdge ≤ AddressWidth.w32.roomLimit)
    (placeFit : isolatedPid P A N cells folds * bRecord ≤ AddressWidth.w32.roomLimit) :
    4 * wlR W heap ps T + 2 ≤ Usize.max ∧
    AddressWidth.w32.fits heap.cells.val.length bCell ∧
    AddressWidth.w32.fits W.renamer.memo.entries.val.length bKeyEntry ∧
    AddressWidth.w32.fits ps.length bRecord ∧
    AddressWidth.w32.fits T.length bClassEdge ∧
    AddressWidth.w32.fits W.reached.entries.val.length bClassEdge := by
  have ren := (ledger_memo_card ledger valid).trans memo
  have met := ledger.roots.trans_eq classes
  have reached := (length_le_card_rel ledger.reachedNodup ledger.reached
    fun _ _ _ _ _ a b => reachRel_inj valid a b).trans
      (ledger.reachedCard.trans (roots.trans_eq classes))
  rw [tableKeys_length] at reached
  refine ⟨?_, used,
    AddressWidth.fits_of_room ((Nat.mul_le_mul_right _ ren).trans memoFit) (by decide),
    AddressWidth.fits_of_room ((Nat.mul_le_mul_right _ count).trans placeFit) (by decide),
    AddressWidth.fits_of_room ((Nat.mul_le_mul_right _ met).trans classFit) (by decide),
    AddressWidth.fits_of_room ((Nat.mul_le_mul_right _ reached).trans classFit) (by decide)⟩
  have word : 4294967295 ≤ Usize.max := by scalar_tac
  unfold wlR
  simp only [AddressWidth.fits, AddressWidth.allocationLimit, AddressWidth.roomLimit,
    AddressWidth.bits, bCell, bRecord, bKeyEntry,
    bClassEdge] at used memoFit classFit placeFit
  omega

/-- The accepted Rust call fixes one set of folds for the memo, places and
heap. The world may be a prefix of either traversal. -/
theorem admittedIsolatedLedger {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {c : Ctx} {A : Annotations} {L : Limits} (inputs : BudgetInputs rp ra c.prog A)
    {rows : Usize} (rowsEq : rows.val = L.rows) (rowsFit : rows.val < nameLimit)
    {initial cost : U64} {room : U128}
    (call : plan.query_room_for rp ra rows initial cost true = .ok room)
    (admit : room.val ≤ AddressWidth.w32.roomLimit) :
    ∃ (folds : plan.room.Folds) (reg : plan.room.Regions) (base : Nat),
      (∃ (sh : plan.Shared) (bound kept measured : U128) (perMember : Nat),
        List.Forall₂ (fun (v : alloc.vec.Vec plan.occurrences.Occurrence) (p : Definition × Nat) =>
          List.Forall₂ (OccurrenceRep rp ra) v.val (p.1.occs A p.2 0)) sh.occs.val c.prog.definitions.zipIdx ∧
        bound.val = cl (c.prog.bound A L.rows) ∧ kept.val = cl perMember ∧
        plan.room.total_and_explanation rp ra (alloc.vec.Vec.deref sh.occs) bound initial cost kept =
          .ok measured ∧
        base = measured.val + 2 * (c.prog.bound A L.rows * c.prog.bound A L.rows)) ∧
      RequestFields c.prog A L.rows cost.val folds ∧
      (base + (walkHeap c.prog A L.rows folds reg + Hsup c.prog cost.val +
        Hureq c.prog A L.rows (cost.val / 24))) * bCell ≤ AddressWidth.w32.roomLimit ∧
      RequestCharges c.prog A L.rows cost.val folds reg ∧
      RequestRegions c.prog A L.rows cost.val reg ∧
      ∀ {nodes : List ir.program.Node} {U : Univ}
        {heap1 heap : eval.heap.Heap} {W : eval.query.world.World}
        {ps : List Place} {T : List Key} {rs : Runs} {G : List SObj},
      LedgerInv nodes c.prog A L.rows U heap1 W heap ps T rs G →
      WfHeap nodes heap →
      heap1.cells.val.length + (∑ p ∈ U.activeRuns T, U.mult p * U.dr p) +
        (U.memoAt T).card * Bren c.prog A L.rows + U.obj.card + (U.paidObjs T).card ≤
        base + (walkHeap c.prog A L.rows folds reg +
        Hsup c.prog cost.val + Hureq c.prog A L.rows (cost.val / 24)) →
      (letI : ReadPolicy c.prog := .request c.prog cost.val
       (U.memoAt T).card ≤ Hren c.prog A L.rows) →
      U.rmax ≤ Sw c.prog A L.rows →
      ps.length ≤ isolatedPid c.prog A L.rows cost.val folds →
      4 * wlR W heap ps T + 2 ≤ Usize.max ∧
      AddressWidth.w32.fits heap.cells.val.length bCell ∧
      AddressWidth.w32.fits W.renamer.memo.entries.val.length bKeyEntry ∧
      AddressWidth.w32.fits ps.length bRecord ∧
      AddressWidth.w32.fits T.length bClassEdge ∧
      AddressWidth.w32.fits W.reached.entries.val.length bClassEdge := by
  obtain ⟨sh,sup,rho,folds,reg,bound,kept,base,hsh,occ,hsup,walk,hrho,memo,classes,hb,hk,eq,_,_,_,pid,cap⟩ :=
    admittedIsolatedPlaces inputs rowsEq rowsFit call admit
  rw [← rowsEq] at hsup hrho hb hk pid cap ⊢
  obtain ⟨fields, regional⟩ := walk.fieldsRegions inputs hsh rowsFit hsup
  have regions := regional hrho
  refine ⟨folds, reg, base.val + 2 * (c.prog.bound A rows.val * c.prog.bound A rows.val),
    ⟨sh,bound,kept,base,_,occ,hb,hk,eq,rfl⟩, fields, cap, fields.exactCharges pid cap, regions, ?_⟩
  intro nodes U heap1 heap W ps T rs G ledger valid aggregate ren reached slots
  have used := ledgerWithinAggregate ledger valid aggregate
  apply isolatedLedgerFits ledger valid _ _ reached (regions.swEq classes).symm slots memo classes pid
  · exact AddressWidth.fits_of_room ((Nat.mul_le_mul_right _ used).trans cap) (by decide)
  · rw [regions.hrenEq memo]
    exact ren

/-- At each world state, the request-specific heap and place count suffice for
the recall measure and the physical vectors of cells, memo entries and records. -/
theorem requestLedgerFits {P : Program} {A : Annotations} {N cells base : Nat}
    {nodes : List ir.program.Node} {U : Univ} {Dr : Place → Nat}
    {heap1 heap : eval.heap.Heap} {W : eval.query.world.World}
    {ps : List Place} {T : List Key} {rs : Runs} {G : List SObj}
    (admit : P.queryRoom A N cells base ≤ AddressWidth.w32.roomLimit)
    (ledger : LedgerInv nodes P A N U heap1 W heap ps T rs G)
    (valid : WfHeap nodes heap) (static : StaticFits P A N U Dr heap1)
    (initial : heap1.cells.val.length ≤ base)
    (request : U.obj.card ≤ Hsup P cells + Hureq P A N (cells / 24))
    (count : ps.length ≤ Pid P A N cells) :
    4 * wlR W heap ps T + 2 ≤ Usize.max ∧
    AddressWidth.w32.fits heap.cells.val.length bCell ∧
    AddressWidth.w32.fits W.renamer.memo.entries.val.length bKeyEntry ∧
    AddressWidth.w32.fits ps.length bRecord := by
  have load := ledger_load_for ledger valid static initial request count
  have limit := requestWorldFits admit
  have heapBound := ledger_cells_for ledger static initial request (m := 0)
    (by simpa using ledger_memo_card ledger valid)
  obtain ⟨-, memo, places, -⟩ := RoomCount.queryRoom_terms_for P A N cells base
  refine ⟨by omega, (requestHeapFits admit (by simpa using heapBound)).1, ?_, ?_⟩
  · exact AddressWidth.fits_of_room
      ((Nat.mul_le_mul_right _ (ledger_memo ledger valid static)).trans (memo.trans admit)) (by decide)
  · exact AddressWidth.fits_of_room
      ((Nat.mul_le_mul_right _ count).trans (places.trans admit)) (by decide)

end Lemma.Bytes
