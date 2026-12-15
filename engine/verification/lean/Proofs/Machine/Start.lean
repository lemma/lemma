module
public import Proofs.Machine.Top

/-! Package M (the machine): the root places of a context, and the context that the run starts from. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem start_roots {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {L : Limits}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hinit : InitialHeap heap)
    (hrepr : c.Representable) (hS : Setup c c.ann L) :
    ∃ (roots : alloc.vec.Vec eval.outcome.Place) (heap1 : eval.heap.Heap) (psR : List Place),
      eval.context.Ctx.root_places ctx heap = .ok (roots, heap1) ∧ HeapExtends heap heap1 ∧
      WfHeap ctx.program.exprs.nodes.val heap1 ∧ CellsSmall heap1 ∧
      heap1.cells.val.length ≤ 2 ^ 40 + 2 ^ 32 + 1 ∧ psR.length < 2 ^ 32 ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) roots.val psR ∧
      ∀ π, c.RootPlace π ↔ π ∈ psR := by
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
  have hspec := root_places_spec hrep hwf hinit.2 hroot hroom
  obtain ⟨r, hr, hext, hwf1, hcs1, ⟨D, hD, hlen, hrl⟩, ps, hps, hiff⟩ := spec_imp_exists hspec
  have hmem := (hcount D (List.mem_of_getElem? hD)).1
  unfold nameLimit at hmem
  have h40 := hinit.1
  refine ⟨r.1, r.2, ps, hr, hext, hwf1, hcs1, by omega, ?_, hps, hiff⟩
  have := List.Forall₂.length_eq hps
  omega

/-- The context that a run starts from: the memo is empty, and the heap has room. -/
theorem start_env {ctx : eval.context.Ctx} {heap heap1 : eval.heap.Heap} {c : Ctx} {L : Limits}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hrepr : c.Representable)
    (hδ : c.δ = δRust) (hS : Setup c c.ann L) (hext : HeapExtends heap heap1)
    (hwf1 : WfHeap ctx.program.exprs.nodes.val heap1) (hcs1 : CellsSmall heap1)
    (hlen : heap1.cells.val.length ≤ 2 ^ 40 + 2 ^ 32 + 1) {m : eval.outcome.Memo}
    (hm0 : m.entries.val = []) (hmx : MemoIndexAgrees m) (hms : m.slots.val.length = 16) :
    AnswerEnv ctx heap1 c L m [] := by
  have hmax := usizeMax_of hrepr
  refine ⟨ctxRep_mono hext hwf hrep, wfCtx_mono hext hwf1 hwf, hrepr, hδ, hS, ?_, ?_, ?_, hcs1,
    ?_⟩
  · exact ⟨by rw [hm0]; exact List.Forall₂.nil, fun i e h => by simp at h, hmx⟩
  · exact ⟨List.nodup_nil, fun i e h => by simp at h⟩
  · unfold HeapRoom
    omega
  · unfold Lemma.Bytes.MemoDoubled
    rw [hm0, hms]
    exact Lemma.Bytes.doubled_new

end Lemma.Machine
