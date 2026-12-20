module
public import Proofs.Machine.Reps
public import Proofs.Steps.ListsDown
public import Proofs.Memo.Slots
public import Proofs.Query.ReqValSize
public import Proofs.Steps.GivenArg

/-! What the rule of a place starts from is kept when the heap grows: the
representation of the request, the context, and the memo (`StepEnv`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Link.HeapSpec Lemma.Ir

/-- The request stands for the same keys when cells are added to the heap. -/
theorem requestRep_mono {heap heap' : eval.heap.Heap} (hext : HeapExtends heap heap')
    (hw : PartsBelow heap)
    {rq : eval.request.Request} {f : Key → Option Ir.ReqVal} (hr : RequestRep heap rq f)
    (hrq : WfRequest heap rq) : RequestRep heap' rq f := by
  refine ⟨fun e he => ?_, fun k x => ⟨fun hf => ?_, fun hex => ?_⟩, hr.2.2⟩
  · obtain ⟨k, x, h1, h2⟩ := hr.1 e he
    exact ⟨k, x, Lemma.Link.HeapSpec.pathRep_mono hext h1, heapExtends_reqVal hext h2⟩
  · obtain ⟨i, e, hi, h1, h2, h3⟩ := (hr.2.1 k x).mp hf
    refine ⟨i, e, hi, Lemma.Link.HeapSpec.pathRep_mono hext h1, ?_, heapExtends_reqVal hext h3⟩
    intro j e' hj he' hpath
    exact h2 j e' hj he' (pathDown hext hw hpath (hrq.2 e' (List.mem_of_getElem? he')).1)
  · obtain ⟨i, e, hi, h1, h2, h3⟩ := hex
    have hein : e ∈ rq.entries.val := List.mem_of_getElem? hi
    obtain ⟨k0, x0, hk0, hx0⟩ := hr.1 e hein
    have hkk : k0 = k := pathFun (Lemma.Link.HeapSpec.pathRep_mono hext hk0) _ h1
    subst hkk
    have hxx : x0 = x := Lemma.Link.gv_reqValRep_fun (heapExtends_reqVal hext hx0) _ h3
    subst hxx
    refine (hr.2.1 k0 x0).mpr ⟨i, e, hi, hk0, ?_, hx0⟩
    intro j e' hj he' hpath
    exact h2 j e' hj he' (Lemma.Link.HeapSpec.pathRep_mono hext hpath)

theorem wfRequest_mono {heap heap' : eval.heap.Heap} (hext : HeapExtends heap heap')
    {rq : eval.request.Request} (h : WfRequest heap rq) : WfRequest heap' rq :=
  ⟨h.1, fun e he => ⟨lt_of_lt_of_le (h.2 e he).1 hext.length_le, (h.2 e he).2⟩⟩

/-- The context stands for the same context when cells are added to the heap. -/
theorem ctxRep_mono {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap} {c : Ctx}
    (hext : HeapExtends heap heap') (hw : WfCtx ctx heap) (h : CtxRep ctx heap c) :
    CtxRep ctx heap' c :=
  ⟨h.1, h.2.1, requestRep_mono hext hw.2.2.1.2.1 h.2.2 hw.2.2.2.1⟩

theorem wfCtx_mono {ctx : eval.context.Ctx} {heap heap' : eval.heap.Heap}
    (hext : HeapExtends heap heap')
    (hw' : WfHeap ctx.program.exprs.nodes.val heap') (hw : WfCtx ctx heap) :
    WfCtx ctx heap' :=
  ⟨hw.1, hw.2.1, hw', wfRequest_mono hext hw.2.2.2.1, hw.2.2.2.2⟩

theorem memoRep_mono' {c : Ctx} {nodes : List ir.program.Node} {heap heap' : eval.heap.Heap}
    (hext : HeapExtends heap heap') {m : eval.outcome.Memo} {es : List Entry}
    (h : MemoRep c nodes heap m es) : MemoRep c nodes heap' m es :=
  heapExtends_memo hext h

/-- What a rule of the machine starts from, but for the room of the heap, which the machine checks
before every rule (`place_room`): a memo of the Rust for an answer `es` of `c`, whose index has
between twice and four times as many slots as entries, and at least 16 (`MemoDoubled`: the memo of
the machine only pushes). The machine runs every rule from the memo of an answer. -/
def AnswerEnv (ctx : eval.context.Ctx) (heap : eval.heap.Heap) (c : Ctx)
    (memo : eval.outcome.Memo) (es : List Entry) : Prop :=
  CtxRep ctx heap c ∧ WfCtx ctx heap ∧ c.Representable ∧ c.δ = δRust ∧ Setup c c.ann ∧
    MemoRep c ctx.program.exprs.nodes.val heap memo es ∧ IsAnswer c es ∧
    CellsSmall heap ∧ Lemma.Bytes.MemoDoubled memo

/-- The memo of an answer is a memo that a rule starts from, in a heap that has room. -/
theorem AnswerEnv.step {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (h : AnswerEnv ctx heap c memo es)
    (room : HeapStepRoom heap) : StepEnv ctx heap c memo es :=
  ⟨h.1, h.2.1, .of_representable h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    memoEntriesRep_of_memoRep h.2.2.2.2.2.1, memoOk_of_answer h.2.2.2.2.2.2.1, room,
    h.2.2.2.2.2.2.2.1⟩

/-- The index of the memo of an answer is `MemoDoubled`. -/
theorem AnswerEnv.doubled {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    {memo : eval.outcome.Memo} {es : List Entry} (h : AnswerEnv ctx heap c memo es) :
    Lemma.Bytes.MemoDoubled memo :=
  h.2.2.2.2.2.2.2.2

end Lemma.Machine
