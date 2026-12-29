module
public import Proofs.Query.StableWideQueryCost
public import Proofs.Query.ConditionDependencies
public import Proofs.Query.StrictDispatch
public import Proofs.Query.KeySort

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Ir Lemma.Size

namespace Lemma.Link.QueryContract

open Lemma.Link.QueryTop Lemma.Link.HeapSpec Execution.Conditions

theorem required_keys_call {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) :
    eval.required_keys ctx heap1 memo place ⦃ r =>
      DependencyFound ctx.program.exprs.nodes.val heap1 c π r.2 r.1 ⦄ := by
  obtain ⟨hrep1, hwf1c, hsm1, -⟩ := _root_.id hin
  obtain ⟨i,e,found,get,eq⟩ := located hin
  obtain ⟨scan,dispatch,correct⟩ := spec_imp_exists (use_scan_spec hin)
  rw [select_required dispatch found]
  by_cases inspects : scan = true
  · rw [ite_eq_left inspects]
    have allowance := inspection_budget c π
    have count := Execution.Inspection.place_bound hin.setup hin.total hin.entry (i.val+1)
    have credit : Execution.Inspection.Credit c.prog es (i.val+1) ⟨{e.place},∅⟩
        heap1.cells.val.length (heap1.cells.val.length + requiredCost c π) := by
      refine ⟨Execution.Inspection.Scope π.frame,Execution.Inspection.scope_closed _ _,?_,by omega⟩
      intro q hq
      have same : q = e.place := hq
      rw [same,eq]
      exact .inl .refl
    obtain ⟨⟨r,h,t⟩,run,res⟩ := spec_imp_exists (Execution.Inspection.direct hin.total.1 get
      hin.wf.2.2.1 hin.memo hin.wf.1.1 hin.rep.1 hin.wf.2.2.2.2 (entry_small hin) credit)
    simp only [run,uncurry,bind_ok,spec_ok]
    cases r with
    | Err =>
      refine ⟨res.1,fun limit => ?_⟩
      have no := usize_max_lt limit
      have large := res.2
      unfold Full at no
      omega
    | Ok output =>
      obtain ⟨ids,rfl,keys,ext,wf,small⟩ := res
      refine ⟨?_,ext,wf,small hsm1⟩
      rw [correct inspects,← eq]
      exact RequiredLoop.requiredGood_keys keys rfl
  rw [ite_eq_right inspects]
  have hcw : CtxRep (requiredCtx ctx) heap1 (worldOf c .Accepting).ctx :=
    ⟨hrep1.1, hrep1.2.1, emptyRequest_rep heap1, hrep1.2.2.2⟩
  have hwfm : WfCtx (requiredCtx ctx) heap1 :=
    ⟨hwf1c.1, hwf1c.2.1, hwf1c.2.2.1, emptyRequest_wf heap1, hwf1c.2.2.2.2⟩
  obtain ⟨W, hWn, hWctx, hWk, hW⟩ := spec_imp_exists
    (world_new_proof (heap := heap1) (c := c) .Accepting hcw hwfm hsm1
      (fun _ => by simp [requiredCtx, emptyRequest, alloc.vec.Vec.new]))
  obtain ⟨ways,glob,prev,_⟩ := (world_new_held .Accepting).out hWn
  obtain ⟨⟨r,A,out⟩,call,answer⟩ := spec_imp_exists
    (dependencies_direct hin get eq hWctx hWk hW ways glob prev)
  have init : eval.query.world.World.new {ctx with request := emptyRequest}
      eval.query.world.Kind.Accepting = ok W := hWn
  simp only [eval.accepting,request_new_eq,bind_ok,init,call,uncurry,spec_ok]
  exact answer

/-- What `required` returns from the heap `start`: the keys of `Required` in ascending order in an
extension of `start` that is well formed and has small cells, or a stop for the indices. -/
def DependencyAnswer (nodes : List ir.program.Node) (start : eval.heap.Heap) (c : Ctx) (π : Place)
    (out : eval.heap.Heap) :
    core.result.Result eval.query.machine.RequiredKeys eval.storage.Stop → Prop
  | .Ok keys => RequiredGood c π out keys ∧
      HeapExtends start out ∧ WfHeap nodes out ∧ CellsSmall out
  | .Err reason => reason = .Index ∧ ¬ 64 * (start.cells.val.length + requiredCost c π) < 2 ^ Usize.numBits

/-- The search of `required`, and then the sort of its keys. -/
theorem required_call {ctx : eval.context.Ctx} {heap1 : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
    (hin : QueryInputs ctx heap1 c memo es place π) :
    eval.required ctx heap1 memo place ⦃ r =>
      DependencyAnswer ctx.program.exprs.nodes.val heap1 c π r.2 r.1 ⦄ := by
  unfold eval.required
  refine spec_bind (required_keys_call hin) ?_
  rintro ⟨r,out⟩ found
  cases r with
  | Err =>
    simp only [uncurry,KeySort.in_order_err,bind_ok,spec_ok]
    exact found
  | Ok keys =>
    obtain ⟨good,ext,wf,small⟩ := found
    obtain ⟨sorted,call,answer⟩ := KeySort.in_order_ok wf good
    simp only [uncurry,call,bind_ok,spec_ok]
    exact ⟨answer,ext,wf,small⟩

theorem requiredCorrect_holds : RequiredCorrect := by
  intro ctx h c memo es place π hin
  obtain ⟨⟨r,out⟩,call,answer⟩ := spec_imp_exists (required_call hin)
  refine ⟨r,out,call,?_⟩
  cases r with
  | Err => exact answer.1
  | Ok => exact answer.1

end Lemma.Link.QueryContract

namespace Lemma.Size

theorem requiredWork_holds : RequiredWork fun c _ π => requiredCost c π := by
  intro ctx h c memo es place π hin room r out call
  have answer := (post_spec (QueryContract.required_call hin)).out call
  cases r with
  | Ok keys => exact ⟨keys,rfl⟩
  | Err => exact absurd room answer.2

theorem requiredWork_previous : RequiredWork fun c _ π => previousRequiredCost c π := by
  intro ctx heap c memo es place π inputs room
  exact requiredWork_holds ctx heap c memo es place π inputs
    (lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_left (requiredCost_le_previous c π) _)) room)

end Lemma.Size
