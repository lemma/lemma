module

public import Specification.Link.Query

/-! The request that supplies nothing (`Request::new`), which `eval::required` reads: it stands for the
request of no key and it is well formed. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Proofs

namespace Lemma.Link.QueryTop

open Lemma.Link Lemma.Ir

/-! ## The request that supplies nothing -/

/-- The request of `Request::new`. -/
def emptyRequest : eval.request.Request :=
  { values := alloc.vec.Vec.new eval.request.ReqVal,
    entries := alloc.vec.Vec.new (Usize × Usize),
    first := alloc.vec.Vec.new Usize }

/-- The context of `required`: the context with the request that supplies nothing. -/
def requiredCtx (ctx : eval.context.Ctx) : eval.context.Ctx := { ctx with request := emptyRequest }

theorem request_new_eq : eval.request.Request.new = ok emptyRequest := rfl

theorem emptyRequest_rep (heap : eval.heap.Heap) :
    RequestRep heap emptyRequest (fun _ => none) := by
  refine ⟨fun e he => ?_, fun k x => ?_, fun k => ?_⟩
  · simp [emptyRequest, alloc.vec.Vec.new] at he
  · simp [emptyRequest, alloc.vec.Vec.new]
  · simp [emptyRequest, alloc.vec.Vec.new, firstEntry]

theorem emptyRequest_wf (heap : eval.heap.Heap) : WfRequest heap emptyRequest :=
  ⟨fun i v h => by simp [emptyRequest, alloc.vec.Vec.new] at h,
    fun e he => by simp [emptyRequest, alloc.vec.Vec.new] at he⟩

end Lemma.Link.QueryTop
