module
public import Proofs.Query.ConditionBindStep

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution.Conditions

open Lemma.eval query.conditions query.machine PlanRoom

variable {c : Ctx} {d : Region c} {ctx : eval.context.Ctx} {memo : outcome.Memo}
  {root : outcome.Place} {π : Place} {es : List Entry} {h : heap.Heap}
  {ms : Requireds} {W : query.world.World} {ps : List Place}
  {M : Type} {buf : ScanBuffers M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {nodes : List ir.program.Node}

structure BuiltColumns {c : Ctx} (d : Region c) (nodes : List ir.program.Node) (es : List Entry)
    (ms : Requireds) (h out : heap.Heap) (a : Answers) : Prop extends ScanHeap d nodes es h out es.length where
  columns : Columns d out es a
  active : ∀ (i : Nat) (y : Place) (id : Usize), (es.map Entry.place)[i]? = some y → a.rows.val[i]? = some id →
    (id.val ≠ a.sets.val.length - 1 ↔ d.active y)
  count : a.sets.val.length = ms.sets.val.length + 1

abbrev BindOutput (M : Type) := core.result.Result Answers storage.Stop × heap.Heap × M

def BindResult {c : Ctx} (m : Machine) (live : M → List Event → Prop) (prior : List Event)
    (d : Region c) (nodes : List ir.program.Node) (es : List Entry) (ms : Requireds) (h : heap.Heap)
    (direct : Result (BindOutput Unit)) (r : BindOutput M) : Prop :=
  ∃ writes, Addressable m.bits writes ∧
    ((live r.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
      direct = ok (r.1,r.2.1,()) ∧ ∃ a, r.1 = .Ok a ∧ BuiltColumns d nodes es ms h r.2.1 a) ∨
    (r.1 = .Err .Refused ∧ GrowthStop m (prior ++ writes) .Refused))

theorem BindResult.prepend {r : BindOutput M} {writes : List Event} {direct : Result (BindOutput Unit)}
    (result : BindResult m live (prior ++ writes) d nodes es ms h direct r)
    (fit : Addressable m.bits writes) :
    BindResult m live prior d nodes es ms h direct r := by
  obtain ⟨more,space,answer⟩ := result
  rw [List.append_assoc] at answer
  exact ⟨_,fit.append space,answer⟩

abbrev ScanBuffers.loopCall (buf : ScanBuffers M) (W : query.world.World) (ms : Requireds)
    (ctx : eval.context.Ctx) (h : heap.Heap) (memo : outcome.Memo) (state : M) :=
  Answers.columns_loop buf.index buf.frame buf.app buf.flags W.table ms.finished.slice
    ctx.program ctx.annotations ctx.tables ctx.request h memo.entries memo.slots state ms.sets.len

set_option maxHeartbeats 600000 in
theorem SolvedRows.columns_loop_fallible {i : Usize} {a : Answers} {cur : heap.Heap} {state : M}
    {prior : List Event}
    (rows : SolvedRows d ctx.program.exprs.nodes.val W h ms ps)
    (input : QueryInputs ctx h c memo es root π)
    (scans : Scans buf m live d ctx h memo es)
    (valid : ScanHeap d ctx.program.exprs.nodes.val es h cur i.val)
    (bound : BoundRows d ps ms.sets.val.length es i.val cur a)
    (index : i.val ≤ es.length) (here : live state prior) (paid : Passed m prior) :
    (buf.loopCall W ms ctx cur memo state a i
      ⦃ BindResult m live prior d ctx.program.exprs.nodes.val es ms h
        (directBuffers.loopCall W ms ctx cur memo () a i) ⦄) ∨
    (heapRoom < h.cells.val.length + probeCells d es es.length + 1 ∧
      ∃ out, directBuffers.loopCall W ms ctx cur memo () a i = ok (.Err .Index,out,())) := by
  have count : memo.entries.len.val = es.length := input.memo.1.length_eq
  unfold ScanBuffers.loopCall Answers.columns_loop
  conv in (occs := *) (loop _ (cur,(),a,i)) => rw [loop.eq_1]
  rw [loop.eq_1]
  dsimp only [uncurry]
  by_cases lt : i < memo.entries.len
  case neg =>
    left
    have done : i.val = es.length := by scalar_tac
    rw [done] at valid bound
    simp only [Answers.columns_loop.body,lt,↓reduceIte,bind_ok,spec_ok]
    exact ⟨[],by simp [Addressable],.inl ⟨by simpa using here,by simpa using paid,rfl,
      a,rfl,valid,bound.finish,bound.activity,bound.count⟩⟩
  have inside : i.val < es.length := by scalar_tac
  have get := List.getElem?_eq_getElem inside
  obtain ⟨entry,read,rel⟩ := Lemma.Link.forall₂_getElem?' input.memo.1 get
  obtain ⟨id,call,slot⟩ := spec_imp_exists (rows.slot rel.1)
  simp only [Answers.columns_loop.body,lt,↓reduceIte,vec_index_ok read,bind_ok,call]
  rcases bind_step_fallible input scans valid bound get slot here paid with
    ⟨writes,fit,dst,out,next,answer⟩ | ⟨large,out,failed⟩
  case inr =>
    unfold ScanBuffers.bind at failed
    refine .inr ⟨large,out,?_⟩
    simp only [failed,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err]
  rcases answer with ⟨run,plain,alive,pass,grew,updated⟩ | ⟨run,denied⟩
  · obtain ⟨j,inc,eq⟩ := ga_add_one i (by have := memo.entries.property; scalar_tac)
    rw [← eq] at grew updated
    unfold ScanBuffers.bind at run plain
    simp only [run,plain,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,inc]
    refine (rows.columns_loop_fallible (i := j) input scans grew updated (by omega) alive pass).imp_left ?_
    exact fun done => spec_mono done fun _ result => result.prepend fit
  · left
    unfold ScanBuffers.bind at run
    simp only [run,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,WorldId.from_err,spec_ok]
    exact ⟨writes,fit,.inr ⟨rfl,denied⟩⟩
termination_by es.length - i.val
decreasing_by omega

theorem SolvedRows.columns_loop {i : Usize} {a : Answers} {cur : heap.Heap} {state : M}
    {prior : List Event}
    (rows : SolvedRows d ctx.program.exprs.nodes.val W h ms ps)
    (input : QueryInputs ctx h c memo es root π)
    (space : h.cells.val.length + probeCells d es es.length + 1 ≤ heapRoom)
    (scans : Scans buf m live d ctx h memo es)
    (valid : ScanHeap d ctx.program.exprs.nodes.val es h cur i.val)
    (bound : BoundRows d ps ms.sets.val.length es i.val cur a)
    (index : i.val ≤ es.length) (here : live state prior) (paid : Passed m prior) :
    buf.loopCall W ms ctx cur memo state a i
      ⦃ BindResult m live prior d ctx.program.exprs.nodes.val es ms h
        (directBuffers.loopCall W ms ctx cur memo () a i) ⦄ := by
  exact (rows.columns_loop_fallible input scans valid bound index here paid).resolve_right
    (fun overflow => (Nat.not_lt.mpr space) overflow.1)

end Lemma.Ir.Execution.Conditions
