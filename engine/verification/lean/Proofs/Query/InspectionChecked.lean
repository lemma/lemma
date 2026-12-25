module
public import Proofs.Query.InspectionLaunch
public import Proofs.Query.RustGraphFinish
public import Proofs.Query.InspectionDispatch
public import Proofs.Steps.GivenAmountLoopEq
public import Proofs.Plan.CheckedTable

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Inspection

open Lemma.eval PlanRoom query.inspection query.machine plan.occurrences.Direct.Insts QueryRequired
open QueryGraph QueryTable

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {ctx : eval.context.Ctx} {memo : outcome.Memo}
    {h : heap.Heap} {root flag word entry : Usize}

theorem checked_scan {c : Ctx} {es : List Entry} {e : Entry} {bound : Nat}
    (law : IsAnswer c es) (get : es[root.val]? = some e)
    (wf : WfHeap ctx.program.exprs.nodes.val h) (rep : MemoRep c ctx.program.exprs.nodes.val h memo es)
    (credit : Credit c.prog es (root.val+1) ⟨{e.place},∅⟩ h.cells.val.length bound)
    (exprs : WfExprs ctx.program.exprs.nodes.val)
    (prog : ProgramRep ctx.program c.prog) (tables : TablesRep ctx.program ctx.annotations ctx.tables)
    (merge : MergeHost host m live word entry) (runtime : StrictHost host m live)
    (width : m.bits = Usize.numBits) (room : bound + 1 ≤ Usize.max)
    (layout : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (small : ∀ a ∈ es, a.place.expr.strictParts.length ≤ bound)
    (fresh : FreshHost Bool host m live flag) (bytes : (root.val+1)*flag.val < 2 ^ (m.bits-1))
    (active : live state prior) (paid : Passed m prior) :
    try_scan (table.IndexBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
      (steps.ApplicationBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
      ctx h memo root state ⦃ ScanComplete m live prior {k | InspectionRequired c.prog e.place k}
        (try_scan Lemma_irEvalTableIndexBuffer Lemma_irEvalCellsFrameBuffer
          Lemma_irEvalStepsApplicationBuffer (Lemma_irPlanPremisesTableBuffer _)
          ctx h memo root ()) ⦄ := by
  have within := (List.getElem?_eq_some_iff.mp get).1
  have cap : es.length ≤ Usize.max := rep.1.length_eq ▸ memo.entries.property
  exact (visits law exprs prog tables merge runtime width room layout items small).start_scan
    merge fresh width (by omega) bytes (by omega) (fun _ _ => Ready.initial law get wf rep credit) active paid

theorem checked {c : Ctx} {es : List Entry} {e : Entry} {bound : Nat}
    (law : IsAnswer c es) (get : es[root.val]? = some e)
    (wf : WfHeap ctx.program.exprs.nodes.val h) (rep : MemoRep c ctx.program.exprs.nodes.val h memo es)
    (credit : Credit c.prog es (root.val+1) ⟨{e.place},∅⟩ h.cells.val.length bound)
    (exprs : WfExprs ctx.program.exprs.nodes.val)
    (prog : ProgramRep ctx.program c.prog) (tables : TablesRep ctx.program ctx.annotations ctx.tables)
    (merge : MergeHost host m live word entry) (runtime : StrictHost host m live)
    (width : m.bits = Usize.numBits) (room : bound + 1 ≤ Usize.max)
    (layout : (bound + 1) * 96 < 2 ^ (m.bits - 1)) (items : 65536 * 8 < 2 ^ (m.bits - 1))
    (small : ∀ a ∈ es, a.place.expr.strictParts.length ≤ bound)
    (fresh : FreshHost Bool host m live flag) (bytes : (root.val+1)*flag.val < 2 ^ (m.bits-1))
    (active : live state prior) (paid : Passed m prior) :
    try_inspection (table.IndexBuffer.Blanket host) (cells.FrameBuffer.Blanket host)
      (steps.ApplicationBuffer.Blanket host) (plan.premises.TableBuffer.Blanket _ host)
      ctx h memo root state ⦃ Complete m live prior {k | InspectionRequired c.prog e.place k}
        (try_inspection Lemma_irEvalTableIndexBuffer Lemma_irEvalCellsFrameBuffer
          Lemma_irEvalStepsApplicationBuffer (Lemma_irPlanPremisesTableBuffer _)
          ctx h memo root ()) ⦄ := by
  have within := (List.getElem?_eq_some_iff.mp get).1
  have cap : es.length ≤ Usize.max := rep.1.length_eq ▸ memo.entries.property
  exact (visits law exprs prog tables merge runtime width room layout items small).start
    merge fresh width (by omega) bytes (by omega) (fun _ _ => Ready.initial law get wf rep credit) active paid

end Lemma.Ir.Execution.Inspection
