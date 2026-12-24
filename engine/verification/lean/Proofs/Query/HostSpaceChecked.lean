module
public import Proofs.Query.HostSpaceResume
public import Proofs.Query.HostSpaceTotal
public import Proofs.StepRefinesAll
public import Proofs.Steps.CursorFinal
public import Proofs.Determinism

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {s : InferenceLayout} {a : StrictAbi s} {t : TableAbi} {pending : Usize}
    {abi : DependencyAbi} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {E : List Entry} {state : M} {prior : List Event}

/-- The ABI size of a stack record is independent of the allocator's
    decision and of the scheduling prefix that elicited the observation. -/
def PendingLayout (host : storage.Storage M) : Prop :=
  ∀ (state : M) (dst : alloc.vec.Vec stacks.Pending) (cap stride : Usize),
    host.layout false state dst = ok ((cap,stride),dst) → stride.val ≤ 24

open Lemma.Machine in
/-- Derive the total call and both dependency continuations from the
    same storage observations. The allocation decision can depend on the
    entire prefix. The numerical bound excludes layout and index stops. -/
theorem StrictVectors.checked (v : StrictVectors host m live a) (tables : TableVectors v.strict t)
    (passes : ∀ {state xs}, live state xs → Passed m xs) (layout : ForwardLayout v.strict)
    (indices : IndexLive m live) (stack : QueryVector stacks.Pending host m live pending)
    (native : PendingLayout host)
    (q : DependencyVectors (tables.machine v.width passes layout) abi)
    (dense : abi.dense.val ≤ 32) (rows : abi.row = s.row)
    (here : live state prior)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (small : CellsSmall heap)
    (fits : c.Fits) (precision : c.δ = δRust) (setup : Setup c c.ann) (law : TotalLaw c E)
    (bytes : stepBytes E (workFromCells c E heap.cells.val.length) < 2 ^ (m.bits - 1)) :
    eval.try_total host ctx heap state ⦃ r => match r.1 with
      | .Err reason => (Stopped (workFromCells c E heap.cells.val.length) reason ∨
          ExplainFailure m prior reason) ∧ TotalRefused m prior reason
      | .Ok memo => TotalResult ctx r.2 c memo heap ∧
          TotalContinuation host m live state prior ctx heap memo r.2 ∧
          DependencyResponse (tables.machine v.width passes layout) abi state prior ctx heap c memo r.2 ⦄ := by
  let access := v.total tables passes layout indices stack q.entries dense (rows ▸ q.headers)
  refine spec_mono (checked_total_resume stepRefines stepCursor_proof determinism access
    v.heapStorage.frames q.entries.fresh v.width here (passes here) hrep hwf small fits precision
    setup law) ?_
  rintro ⟨answer,out⟩ result
  cases answer with
  | Err reason =>
    refine ⟨result.1,result.2 (TotalRoom.of_stepBytes bytes ?_) dense⟩
    intro start before state stack events b hist observed
    exact native _ _ _ _ observed.layout
  | Ok memo => exact ⟨result.1,result.2,q.resume v.idHeaders.fresh result.1 result.2⟩

end Lemma.Ir.Execution
