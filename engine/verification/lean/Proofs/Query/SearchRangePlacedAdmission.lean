module
public import Proofs.Query.SearchRangePlacedStep
public import Proofs.Query.PlacedKeyedWrites
public import Proofs.Query.SearchRangeIsolated
public import Proofs.Machine.RequestTotal
public import Proofs.Encode.Paths

/-! The concrete operator calls of the placed machine use the same
request-local length limits as its search visits. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine

namespace Lemma.Link.QuerySearch

open RoomQ

/-- Neither the initial request nor its replay stores a list, a keyed
table or a dimension before evaluation. -/
theorem pathCellsFit {heap : eval.heap.Heap}
    (paths : ∀ c ∈ heap.cells.val, c = .PathEnd ∨ ∃ p s, c = .PathPush p s) :
    CellsSmall heap ∧ HeapRanges heap := by
  constructor <;> intro c mem <;> rcases paths c mem with rfl | ⟨p,s,rfl⟩ <;>
    simp [CellSmall,CellRanges,idLens,rowLens,dimLens]

theorem pathHeapFit (T : List Key) (hl : T.length < Usize.max) :
    CellsSmall (Encode.pathHeap T hl) ∧ HeapRanges (Encode.pathHeap T hl) := by
  apply pathCellsFit
  intro c mem
  rw [Encode.pathHeap_cells] at mem
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  exact Encode.pathCells_isPath get

theorem placedStepWritesIsolated {rp : ir.program.Program} {ra : ir.annotations.Annotations}
    {c : Ctx} {L : Limits} (inputs : BudgetInputs rp ra c.prog c.ann)
    {rows : Usize} (rowsEq : rows.val = L.rows) (rowsFit : rows.val < nameLimit)
    {initial cost : U64} {room : U128}
    (call : plan.query_room_for rp ra rows initial cost true = ok room)
    (admit : room.val ≤ AddressWidth.w32.roomLimit) (request : c.RequestCostWithin cost.val)
    {ctx : eval.context.Ctx} :
    Lmax c.prog c.ann L.rows * (1 + κ c.prog) < Usize.max ∧ PlacedStepWrites ctx c L := by
  have raw := keyedRawIsolated (c := c) (L := L) inputs rowsEq rowsFit call admit
  have buffers := StepBuffers.isolated (c := c) (L := L) inputs rowsEq rowsFit call admit
  have limit : AddressWidth.w32.roomLimit < Usize.max := by
    simp only [AddressWidth.roomLimit, AddressWidth.bits]
    scalar_tac
  refine ⟨((Nat.le_mul_of_pos_right _ (show 0 < bOutcome by decide)).trans raw).trans_lt limit, ?_⟩
  intro h m es p π s hv E env ans ref all sub has side rep ranges step ext wf small fit
  exact step_ranges_except_keyed buffers request env ans ref all sub has rep ranges
    (fun keyed => step_ranges_keyed raw env ans ref all sub has rep ranges side keyed step ext wf small fit)
    step ext wf small fit

end Lemma.Link.QuerySearch
