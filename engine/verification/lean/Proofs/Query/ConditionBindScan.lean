module
public import Proofs.Query.ConditionBindSlot
public import Proofs.Query.InspectionChecked
public import Proofs.Memo.Denial

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions query.machine QueryRequired QueryContract PlanRoom
open plan.occurrences.Direct.Insts

variable {c : Ctx} {d : Region c} {ctx : eval.context.Ctx} {memo : outcome.Memo}
  {root : outcome.Place} {π : Place} {es : List Entry} {e : Entry} {h cur out : heap.Heap}
  {i : Usize} {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {word slot stride flag : Usize} {bound : Nat}

/-- Heap information needed between inspections of the same total memo. -/
structure ScanHeap {c : Ctx} (d : Region c) (nodes : List ir.program.Node) (es : List Entry)
    (h cur : heap.Heap) (i : Nat) : Prop where
  ext : HeapExtends h cur
  wf : WfHeap nodes cur
  small : CellsSmall h → CellsSmall cur
  cells : cur.cells.val.length ≤ h.cells.val.length + probeCells d es i

theorem ScanHeap.skip {nodes : List ir.program.Node} {j : Nat} (s : ScanHeap d nodes es h cur j) :
    ScanHeap d nodes es h cur (j+1) :=
  { s with cells := s.cells.trans (Nat.add_le_add_left (probeCells_mono d es (Nat.le_succ j)) _) }

structure ScanBuffers (M : Type) where
  index : table.IndexBuffer M
  frame : cells.FrameBuffer M
  app : steps.ApplicationBuffer M
  flags : plan.premises.TableBuffer M Bool

abbrev directBuffers : ScanBuffers Unit :=
  ⟨Lemma_irEvalTableIndexBuffer,Lemma_irEvalCellsFrameBuffer,Lemma_irEvalStepsApplicationBuffer,
    Lemma_irPlanPremisesTableBuffer _⟩

abbrev checkedBuffers (host : storage.Storage M) : ScanBuffers M :=
  ⟨table.IndexBuffer.Blanket host,cells.FrameBuffer.Blanket host,
    steps.ApplicationBuffer.Blanket host,plan.premises.TableBuffer.Blanket _ host⟩

abbrev ScanBuffers.scan (buf : ScanBuffers M) :=
  query.inspection.try_scan buf.index buf.frame buf.app buf.flags

/-- Only probes at finished slots can request a scan. The direct computation
    fixes the exact indexed answer and resulting heap for that call. -/
def Scans {c : Ctx} (buf : ScanBuffers M) (m : Machine) (live : M → List Event → Prop)
    (d : Region c) (ctx : eval.context.Ctx) (h : heap.Heap) (memo : outcome.Memo) (es : List Entry) :=
  ∀ {i : Usize} {e cur ids out state prior}, es[i.val]? = some e →
    d.active e.place → probe e.place.expr = true →
    ScanHeap d ctx.program.exprs.nodes.val es h cur i.val →
    directBuffers.scan ctx cur memo i () = ok (.Ok ids,out,()) →
    live state prior → Passed m prior →
    ∃ writes, Addressable m.bits writes ∧ ∃ next,
      (buf.scan ctx cur memo i state = ok (.Ok ids,out,next) ∧
        live next (prior ++ writes) ∧ Passed m (prior ++ writes)) ∨
      ∃ failed, buf.scan ctx cur memo i state = ok (.Err .Refused,failed,next) ∧
        GrowthStop m (prior ++ writes) .Refused

theorem direct_scans (m : Machine) :
    Scans directBuffers m (fun _ _ => True) d ctx h memo es := by
  intro i e cur ids out state prior get active probe valid plain here paid
  exact ⟨[],by simp [Addressable],(),.inl ⟨plain,trivial,by simpa using paid⟩⟩

structure BindBudget (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (word slot stride flag : Usize) (bound : Nat) (es : List Entry) (ms : Requireds) where
  merge : MergeHost host m live word slot
  runtime : StrictHost host m live
  slots : SlotsAt KeySet host m live stride
  rows : FreshHost Usize host m live word
  bits : FreshHost Bool host m live flag
  width : m.bits = Usize.numBits
  room : bound + 1 ≤ Usize.max
  layout : (bound + 1) * 96 < 2 ^ (m.bits - 1)
  items : 65536 * 8 < 2 ^ (m.bits - 1)
  small : ∀ a ∈ es, a.place.expr.strictParts.length ≤ bound
  sets : (ms.sets.val.length + 1) * stride.val < 2 ^ (m.bits - 1)
  indices : es.length * word.val < 2 ^ (m.bits - 1)
  marks : es.length * flag.val < 2 ^ (m.bits - 1)

theorem BindBudget.scans {ms : Requireds}
    (b : BindBudget host m live word slot stride flag bound es ms)
    (input : QueryInputs ctx h c memo es root π)
    (space : h.cells.val.length + probeCells d es es.length + 1 ≤ bound) :
    Scans (checkedBuffers host) m live d ctx h memo es := by
  intro i e cur ids out state prior get active test valid plain here paid
  have credit := probe_room get active test valid.cells space
  have len := (List.getElem?_eq_some_iff.mp get).1
  have bytes := (Nat.mul_le_mul_right flag.val (show i.val + 1 ≤ es.length from len)).trans_lt b.marks
  obtain ⟨⟨r,dst,next⟩,call,writes,fit,result⟩ := spec_imp_exists
    (Inspection.checked_scan input.total.1 get valid.wf (heapExtends_memo valid.ext input.memo)
      credit input.wf.1.1 input.rep.1 input.wf.2.2.2.2 b.merge b.runtime b.width b.room b.layout
      b.items b.small b.bits bytes here paid)
  refine ⟨writes,fit,next,?_⟩
  dsimp only at result
  rcases result with ⟨live',paid',direct,_⟩ | ⟨reason,rfl,stop⟩
  · cases ok_injective (direct.symm.trans plain)
    exact .inl ⟨call,live',paid'⟩
  · obtain rfl := (stop.denied paid fit).1
    exact .inr ⟨dst,call,stop⟩

theorem scan_probe_fallible (input : QueryInputs ctx h c memo es root π)
    (get : es[i.val]? = some e) (active : d.active e.place) (test : probe e.place.expr = true)
    (valid : ScanHeap d ctx.program.exprs.nodes.val es h cur i.val) :
    (∃ ids out, directBuffers.scan ctx cur memo i () = ok (.Ok ids,out,()) ∧
      ScanHeap d ctx.program.exprs.nodes.val es h out (i.val+1) ∧ HeapExtends cur out ∧
      KSet out (.Keys ids) {k | d.seed e.place k}) ∨
    (heapRoom < h.cells.val.length + probeCells d es es.length + 1 ∧
      ∃ out, directBuffers.scan ctx cur memo i () = ok (.Err .Index,out,())) := by
  have credit := probe_credit get active test valid.cells
  obtain ⟨⟨r,out,⟨⟩⟩,call,answer⟩ := spec_imp_exists
    (Inspection.direct_scan input.total.1 get valid.wf (heapExtends_memo valid.ext input.memo)
      input.wf.1.1 input.rep.1 input.wf.2.2.2.2 (entry_small input) credit)
  cases r with
  | Err reason =>
    have eq : reason = .Index := answer.1
    subst reason
    refine .inr ⟨?_,out,call⟩
    have := answer.2
    have := probeCells_le d es (i.val+1)
    omega
  | Ok ids =>
    left
    obtain ⟨keys,ext,wf,small,cells⟩ := answer
    refine ⟨ids,out,call,⟨heapExtends_trans valid.ext ext,wf,small ∘ valid.small,
      Nat.le_of_succ_le_succ cells⟩,ext,?_⟩
    simpa [Region.seed,active,report_probe (c := c) test] using keys

theorem scan_probe (input : QueryInputs ctx h c memo es root π)
    (space : h.cells.val.length + probeCells d es es.length + 1 ≤ heapRoom)
    (get : es[i.val]? = some e) (active : d.active e.place) (test : probe e.place.expr = true)
    (valid : ScanHeap d ctx.program.exprs.nodes.val es h cur i.val) :
    ∃ ids out, directBuffers.scan ctx cur memo i () = ok (.Ok ids,out,()) ∧
      ScanHeap d ctx.program.exprs.nodes.val es h out (i.val+1) ∧ HeapExtends cur out ∧
      KSet out (.Keys ids) {k | d.seed e.place k} := by
  exact (scan_probe_fallible input get active test valid).resolve_right
    (fun overflow => (Nat.not_lt.mpr space) overflow.1)

end Lemma.Ir.Execution.Conditions
