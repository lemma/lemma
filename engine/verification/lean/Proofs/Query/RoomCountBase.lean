module
public import Proofs.Machine.Bytes
public import Proofs.Room.RequestEntryBase
public import Proofs.Query.RoomLedger

/-! The field `base` of `UnivFits`: the heap that `query` and `must`
start with, the heap that `total` returns, has at most `H0` cells.

The initial path cells, root members and expanded request values are charged separately. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Link.RoomCount

open Lemma.Ir Lemma.Ir.Room Lemma.Link Lemma.Machine

/-- The actual input heap and the selected root determine the starting charge. -/
theorem total_heap_le_budget (hSR : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {ctx : eval.context.Ctx} {heap heap1 : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} (hr : CtxRep ctx heap c) (hw : WfCtx ctx heap)
    (hi : InitialHeap heap) (hc : c.Representable) (hδ : c.δ = δRust) (hS : Setup c c.ann L)
    (htot : eval.total ctx heap = .ok (memo, heap1))
    {cells lists shape : Nat} (budget : c.RequestCostWithin cells)
    (hl : RootListsWithin c.prog c.ann lists) (hs : ShapesWithin c.prog c.ann shape)
    (listCap : lists ≤ longest) (shapeCap : shape ≤ largest) (cellCap : cells ≤ 2 ^ 40) :
    ∃ D, c.prog.definitions[c.prog.root]? = some D ∧
      heap1.cells.val.length ≤ heap.cells.val.length + D.members.length + 1 + cells +
        ((RunRates.ofBounds (c.prog.bound c.ann L.rows) lists shape cells).entry + 3) *
          c.prog.bound c.ann L.rows + 2 * (c.prog.bound c.ann L.rows * c.prog.bound c.ann L.rows) := by
  obtain ⟨E, m2, h2, es, ⟨hEl, -⟩, hev, -, ⟨D, hd, hgrow⟩, henv, hsub, -, -⟩ :=
    total_run_from_heap hSR hC hdet hr hw hi hc hδ hS hl hs budget listCap shapeCap cellCap
  rw [hev] at htot
  obtain ⟨-, rfl⟩ : m2 = memo ∧ h2 = heap1 := by simpa using htot
  exact ⟨D, hd, Lemma.Bytes.entryHeapWithin hS budget hEl henv.2.2.2.2.2.2.1 hsub hgrow⟩

theorem total_heap_le_H0 (hSR : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    {ctx : eval.context.Ctx} {heap heap1 : eval.heap.Heap} {c : Ctx} {L : Limits}
    {memo : eval.outcome.Memo} (hr : CtxRep ctx heap c) (hw : WfCtx ctx heap)
    (hi : InitialHeap heap) (hc : c.Representable) (hδ : c.δ = δRust) (hS : Setup c c.ann L)
    (htot : eval.total ctx heap = .ok (memo, heap1)) :
    heap1.cells.val.length ≤ H0 c.prog c.ann L.rows := by
  obtain ⟨D, hd, growth⟩ :=
    total_heap_le_budget hSR hC hdet hr hw hi hc hδ hS htot hc.2.2.2.2.2.2.2.1
      (rootListsWithin_plan hS) (shapesWithin_plan hS) le_rfl le_rfl le_rfl
  have native := (RunRates.ofBounds_le hS.planned.hlimit le_rfl le_rfl (2 ^ 40)).1
  simp only [RunRates.native] at native
  have rate := Nat.mul_le_mul_right (c.prog.bound c.ann L.rows)
    (show (RunRates.ofBounds (c.prog.bound c.ann L.rows) longest largest (2 ^ 40)).entry + 3 ≤ kHeap by
      unfold kHeap
      omega)
  have count := (hc.1.2.2.1.2.2.2.1 D (List.mem_of_getElem? hd)).1
  unfold nameLimit at count
  have initial := hi.1
  unfold H0
  omega

end Lemma.Link.RoomCount
