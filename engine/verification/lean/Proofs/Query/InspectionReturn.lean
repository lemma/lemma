module
public import Proofs.Query.InspectionDirect
public import Proofs.Query.InspectionLaunch

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Inspection

open Lemma.eval PlanRoom query.inspection query.machine plan.occurrences.Direct.Insts QueryRequired
open QueryGraph QueryTable
variable {ctx : eval.context.Ctx} {memo : outcome.Memo} {scan : Scan} {h : heap.Heap}
    {n : Usize} {es : List Entry} {c : Ctx} {keys : Set Key} {bound : Nat}

/-- A returned inspection gives the indexed keys in an extension of the input heap that is well
formed and keeps its cells small. -/
def Returned (nodes : List ir.program.Node) (h : heap.Heap) (bound : Nat) (keys : Set Key)
    (r : Output Unit) : Prop :=
  match r.1 with
  | .Ok output => ∃ ids : query.table.IdSet, output = .Keys ids.items ∧ KSet r.2.1 (.Keys ids) keys ∧
      HeapExtends h r.2.1 ∧ WfHeap nodes r.2.1 ∧ (CellsSmall h → CellsSmall r.2.1)
  | .Err reason => reason = .Index ∧ heapRoom < bound

/-- A successful scan returns the indexed keys in an extension of the input heap.
    The final cell count still has the last unit of the inspection credit. -/
def ScanReturned (nodes : List ir.program.Node) (h : heap.Heap) (bound : Nat)
    (keys : Set Key) (r : ScanOutput Unit) : Prop :=
  match r.1 with
  | .Ok ids => KSet r.2.1 (.Keys ids) keys ∧ HeapExtends h r.2.1 ∧
      WfHeap nodes r.2.1 ∧ (CellsSmall h → CellsSmall r.2.1) ∧ r.2.1.cells.val.length + 1 ≤ bound
  | .Err reason => reason = .Index ∧ heapRoom < bound

theorem ScanReturned.extend {nodes : List ir.program.Node} {out : heap.Heap} {r : ScanOutput Unit}
    (result : ScanReturned nodes out bound keys r) (ext : Lists.Grew nodes h out 1) :
    ScanReturned nodes h bound keys r := by
  unfold ScanReturned at result ⊢
  cases ans : r.1 <;> rw [ans] at result
  case Err => exact result
  case Ok =>
    obtain ⟨stored,tail,wf,small,room⟩ := result
    exact ⟨stored,heapExtends_trans ext.1 tail,wf,fun sm => small (ext.2.2.2 sm),room⟩

theorem direct_loop {n : Usize} {scan : Scan} {h : heap.Heap}
    (valid : Ready ctx.program.exprs.nodes.val c es memo bound keys n.val scan h)
    (answer : IsAnswer c es) (exprs : WfExprs ctx.program.exprs.nodes.val)
    (prog : ProgramRep ctx.program c.prog) (tables : TablesRep ctx.program ctx.annotations ctx.tables)
    (small : ∀ a ∈ es, a.place.expr.strictParts.length ≤ Usize.max) :
    try_scan_loop Lemma_irEvalTableIndexBuffer Lemma_irEvalCellsFrameBuffer
      Lemma_irEvalStepsApplicationBuffer ctx.program ctx.annotations ctx.tables ctx.request
      h memo () n scan ⦃ ScanReturned ctx.program.exprs.nodes.val h bound keys ⦄ := by
  unfold try_scan_loop
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases positive : n > 0#usize
  case neg =>
    have zero : n.val = 0 := by scalar_tac
    rw [zero] at valid
    simp only [try_scan_loop.body,positive,↓reduceIte,bind_ok,spec_ok]
    refine ⟨valid.finish,heapExtends_refl _,valid.2.1,fun small => small,?_⟩
    obtain ⟨s,⟨allowed,_,_,room⟩,_⟩ := valid.2.2.2
    change h.cells.val.length + 1 ≤ bound
    omega
  have pos : 1 ≤ n.val := by scalar_tac
  obtain ⟨j,sub,eq⟩ := gv_sub1 n pos
  have lower : j.val < n.val := by omega
  rw [show n.val = j.val + 1 by omega] at valid
  obtain ⟨index,entry⟩ := valid.size
  have mark := List.getElem?_eq_getElem (show j.val < scan.marks.val.length from index)
  have read := List.getElem?_eq_getElem (show j.val < memo.entries.val.length from entry)
  simp only [try_scan_loop.body,positive,↓reduceIte,sub,bind_ok,vec_index_ok mark]
  cases flag : scan.marks.val[j.val]
  case false =>
    rw [flag] at mark
    simp only [Bool.false_eq_true,↓reduceIte,bind_ok]
    exact direct_loop (n := j) (valid.skip mark) answer exprs prog tables small
  case true =>
    rw [flag] at mark
    obtain ⟨⟨⟨Φ,x⟩,res,rs⟩,he,link⟩ := Lemma.Ir.forall₂_getElem? valid.2.2.1.1 read
    obtain ⟨⟨r,dst,out,u⟩,run,okStep⟩ := spec_imp_exists (direct_step valid answer he mark exprs
      link.1 prog tables (small _ (List.mem_of_getElem? he)))
    cases u
    simp only [↓reduceIte,vec_index_ok read,bind_ok,run,uncurry]
    cases r with
    | Err reason =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
      exact okStep
    | Ok =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      obtain ⟨ext,next⟩ := okStep
      refine spec_mono (direct_loop (n := j) next answer exprs prog tables small) ?_
      exact fun _ result => result.extend ext
termination_by n.val

theorem direct_scan {root : Usize} {e : Entry} (answer : IsAnswer c es) (get : es[root.val]? = some e)
    (wf : WfHeap ctx.program.exprs.nodes.val h) (rep : MemoRep c ctx.program.exprs.nodes.val h memo es)
    (exprs : WfExprs ctx.program.exprs.nodes.val)
    (prog : ProgramRep ctx.program c.prog) (tables : TablesRep ctx.program ctx.annotations ctx.tables)
    (small : ∀ a ∈ es, a.place.expr.strictParts.length ≤ Usize.max) :
    ∀ {amount : Nat}, Credit c.prog es (root.val+1) ⟨{e.place},∅⟩ h.cells.val.length amount →
    try_scan Lemma_irEvalTableIndexBuffer Lemma_irEvalCellsFrameBuffer
      Lemma_irEvalStepsApplicationBuffer (Lemma_irPlanPremisesTableBuffer _)
      ctx h memo root () ⦃ ScanReturned ctx.program.exprs.nodes.val h amount
        {k | InspectionRequired c.prog e.place k} ⦄ := by
  intro amount credit
  have within := (List.getElem?_eq_some_iff.mp get).1
  have cap : es.length ≤ Usize.max := rep.1.length_eq ▸ memo.entries.property
  obtain ⟨len,inc,eq⟩ := ga_add_one root (by omega)
  obtain ⟨v,filled,blank⟩ := spec_imp_exists (unmarked_spec len)
  obtain ⟨ids,plain,empty⟩ := spec_imp_exists idSet_new_spec
  rw [eq] at blank
  have last : v.val[root.val]? = some false := by simp [blank]
  have init := Ready.initial answer get
    wf rep credit blank empty
  rw [← eq] at init
  unfold try_scan
  simp only [inc,bind_ok,Lemma_irPlanPremisesTableBuffer.fresh,uncurry,
    core.result.Result.Insts.CoreOpsTry.branch,filled,direct_new_ids,plain,vec_index_mut_ok last]
  exact direct_loop (n := len) init answer exprs prog tables small

theorem direct {root : Usize} {e : Entry} (answer : IsAnswer c es) (get : es[root.val]? = some e)
    (wf : WfHeap ctx.program.exprs.nodes.val h) (rep : MemoRep c ctx.program.exprs.nodes.val h memo es)
    (exprs : WfExprs ctx.program.exprs.nodes.val)
    (prog : ProgramRep ctx.program c.prog) (tables : TablesRep ctx.program ctx.annotations ctx.tables)
    (small : ∀ a ∈ es, a.place.expr.strictParts.length ≤ Usize.max) :
    ∀ {amount : Nat}, Credit c.prog es (root.val+1) ⟨{e.place},∅⟩ h.cells.val.length amount →
    try_inspection Lemma_irEvalTableIndexBuffer Lemma_irEvalCellsFrameBuffer
      Lemma_irEvalStepsApplicationBuffer (Lemma_irPlanPremisesTableBuffer _)
      ctx h memo root () ⦃ Returned ctx.program.exprs.nodes.val h amount
        {k | InspectionRequired c.prog e.place k} ⦄ := by
  intro amount credit
  unfold try_inspection
  refine spec_bind (direct_scan answer get wf rep exprs prog tables small credit) ?_
  rintro ⟨r,out,⟨⟩⟩ result
  cases r with
  | Err reason =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,bind_ok,spec_ok]
    exact result
  | Ok ids =>
    simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,spec_ok]
    exact ⟨ids,rfl,result.1,result.2.1,result.2.2.1,result.2.2.2.1⟩

end Lemma.Ir.Execution.Inspection
