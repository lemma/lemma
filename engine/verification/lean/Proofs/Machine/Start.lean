module
public import Proofs.Machine.Top

/-! The root places of a context, and the context that the run starts from. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem start_roots_ordered {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hinit : InitialHeap heap)
    (hrepr : c.Representable) (hS : Setup c c.ann L) :
    ∃ (roots : alloc.vec.Vec eval.outcome.Place) (heap1 : eval.heap.Heap) (psR : List Place),
      eval.context.Ctx.root_places ctx heap = .ok (roots, heap1) ∧ HeapExtends heap heap1 ∧
      WfHeap ctx.program.exprs.nodes.val heap1 ∧ CellsSmall heap1 ∧
      heap1.cells.val.length ≤ 2 ^ 40 + 2 ^ 32 + 1 ∧
      (∃ D, c.prog.definitions[c.prog.root]? = some D ∧
        heap1.cells.val.length ≤ heap.cells.val.length + D.members.length + 1) ∧
      psR.length < 2 ^ 32 ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) roots.val psR ∧
      (∃ D, c.prog.definitions[c.prog.root]? = some D ∧
        psR = memberPlaces (.mk c.prog.root [] []) D.members) ∧ ∀ π, c.RootPlace π ↔ π ∈ psR := by
  have hmax := usizeMax_of hrepr
  have hroot : c.prog.root < c.prog.definitions.length := hS.planned.haccepted.htyped.1
  have hcount := hrepr.1.2.2.1.2.2.2.1
  have hroom : ∀ D, c.prog.definitions[c.prog.root]? = some D →
      heap.cells.val.length + D.members.length + 2 < Usize.max := by
    intro D hD
    have := (hcount D (List.mem_of_getElem? hD)).1
    have h40 := hinit.1
    unfold nameLimit at this
    omega
  have hspec := root_places_spec_ordered hrep hwf hinit.2 hroot hroom
  obtain ⟨r, hr, hext, hwf1, hcs1, ⟨D, hD, hlen, hrl⟩, ps, hps, order, hiff⟩ := spec_imp_exists hspec
  have hmem := (hcount D (List.mem_of_getElem? hD)).1
  unfold nameLimit at hmem
  have h40 := hinit.1
  refine ⟨r.1, r.2, ps, hr, hext, hwf1, hcs1, by omega, ⟨D, hD, hlen⟩, ?_, hps, order, hiff⟩
  have := List.Forall₂.length_eq hps
  omega

theorem start_roots {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hinit : InitialHeap heap)
    (hrepr : c.Representable) (hS : Setup c c.ann L) :
    ∃ (roots : alloc.vec.Vec eval.outcome.Place) (heap1 : eval.heap.Heap) (psR : List Place),
      eval.context.Ctx.root_places ctx heap = .ok (roots, heap1) ∧ HeapExtends heap heap1 ∧
      WfHeap ctx.program.exprs.nodes.val heap1 ∧ CellsSmall heap1 ∧
      heap1.cells.val.length ≤ 2 ^ 40 + 2 ^ 32 + 1 ∧
      (∃ D, c.prog.definitions[c.prog.root]? = some D ∧
        heap1.cells.val.length ≤ heap.cells.val.length + D.members.length + 1) ∧
      psR.length < 2 ^ 32 ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) roots.val psR ∧
      ∀ π, c.RootPlace π ↔ π ∈ psR := by
  obtain ⟨roots,h,ps,call,ext,wf,small,size,root,len,rep,-,iff⟩ :=
    start_roots_ordered hrep hwf hinit hrepr hS
  exact ⟨roots,h,ps,call,ext,wf,small,size,root,len,rep,iff⟩

/-- The context that a run starts from: the memo is empty, and the heap has room. -/
theorem start_env_for {ctx : eval.context.Ctx} {heap heap1 : eval.heap.Heap} {c : Ctx} [RunLayout c] {L : Limits}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hrepr : RunLayout.input ctx c L)
    (hδ : c.δ = δRust) (hS : Setup c c.ann L) (hext : HeapExtends heap heap1)
    (hwf1 : WfHeap ctx.program.exprs.nodes.val heap1) (hcs1 : CellsSmall heap1)
    (room : RunLayout.room c heap1) {m : eval.outcome.Memo}
    (hm0 : m.entries.val = []) (hmx : MemoIndexAgrees m) (hms : m.slots.val.length = 16) :
    AnswerEnv ctx heap1 c L m [] := by
  refine ⟨ctxRep_mono hext hwf hrep, wfCtx_mono hext hwf1 hwf, hrepr, hδ, hS, ?_, ?_, ?_, hcs1,
    ?_⟩
  · exact ⟨by rw [hm0]; exact List.Forall₂.nil, fun i e h => by simp at h, hmx⟩
  · exact ⟨List.nodup_nil, fun i e h => by simp at h⟩
  · exact room
  · unfold Lemma.Bytes.MemoDoubled
    rw [hm0, hms]
    exact Lemma.Bytes.doubled_new

theorem start_env {ctx : eval.context.Ctx} {heap heap1 : eval.heap.Heap} {c : Ctx} {L : Limits}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hrepr : c.Representable)
    (hδ : c.δ = δRust) (hS : Setup c c.ann L) (hext : HeapExtends heap heap1)
    (hwf1 : WfHeap ctx.program.exprs.nodes.val heap1) (hcs1 : CellsSmall heap1)
    (hlen : heap1.cells.val.length ≤ 2 ^ 40 + 2 ^ 32 + 1) {m : eval.outcome.Memo}
    (hm0 : m.entries.val = []) (hmx : MemoIndexAgrees m) (hms : m.slots.val.length = 16) :
    AnswerEnv ctx heap1 c L m [] := by
  have hmax := usizeMax_of hrepr
  exact start_env_for hrep hwf hrepr hδ hS hext hwf1 hcs1
    (by change heap1.cells.val.length + 2 ^ 45 ≤ Usize.max; omega) hm0 hmx hms

end Lemma.Machine
