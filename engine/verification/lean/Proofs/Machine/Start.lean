module
public import Proofs.Machine.Top

/-! The root places of a context, and the context that the run starts from. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

/-- `root_places` from a heap that has room (`storage::room`): the places of the members of the root
definition, in their order, in a heap that has a cell more for each and one for the instance. -/
theorem start_roots_ordered {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hcs : CellsSmall heap)
    (hroom : heap.cells.val.length ≤ heapRoom)
    (hrepr : c.Fits) (hS : Setup c c.ann) :
    ∃ (roots : alloc.vec.Vec eval.outcome.Place) (heap1 : eval.heap.Heap) (psR : List Place),
      eval.context.Ctx.root_places ctx heap = .ok (roots, heap1) ∧ HeapExtends heap heap1 ∧
      WfHeap ctx.program.exprs.nodes.val heap1 ∧ CellsSmall heap1 ∧
      heap1.cells.val.length ≤ heap.cells.val.length + rootMembers c + 1 ∧
      List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val heap1) roots.val psR ∧
      (∃ D, c.prog.definitions[c.prog.root]? = some D ∧
        psR = memberPlaces (.mk c.prog.root [] []) D.members) ∧ ∀ π, c.RootPlace π ↔ π ∈ psR := by
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  have hroot : c.prog.root < c.prog.definitions.length := hS.planned.htyped.1
  have space := hrepr.1.items
  have hroom' : ∀ D, c.prog.definitions[c.prog.root]? = some D →
      heap.cells.val.length + D.members.length + 2 < Usize.max := by
    intro D hD
    have members : D.members.length ≤ c.prog.memberCount :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨D, List.mem_of_getElem? hD, rfl⟩)
    omega
  have hspec := root_places_spec_ordered hrep hwf hcs hroot hroom'
  obtain ⟨r, hr, hext, hwf1, hcs1, ⟨D, hD, hlen, hrl⟩, ps, hps, order, hiff⟩ := spec_imp_exists hspec
  refine ⟨r.1, r.2, ps, hr, hext, hwf1, hcs1, ?_, hps, order, hiff⟩
  simp only [rootMembers, hD, Option.map_some, Option.getD_some]
  exact hlen

/-- The context that a run starts from: the memo is empty. -/
theorem start_env {ctx : eval.context.Ctx} {heap heap1 : eval.heap.Heap} {c : Ctx}
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hrepr : c.Fits)
    (hδ : c.δ = δRust) (hS : Setup c c.ann) (hext : HeapExtends heap heap1)
    (hwf1 : WfHeap ctx.program.exprs.nodes.val heap1) (hcs1 : CellsSmall heap1)
    {m : eval.outcome.Memo}
    (hm0 : m.entries.val = []) (hmx : MemoIndexAgrees m) (hms : m.slots.val.length = 16) :
    AnswerEnv ctx heap1 c m [] := by
  refine ⟨ctxRep_mono hext hwf hrep, wfCtx_mono hext hwf1 hwf, hrepr, hδ, hS, ?_, ?_, hcs1, ?_⟩
  · exact ⟨by rw [hm0]; exact List.Forall₂.nil, fun i e h => by simp at h, hmx⟩
  · exact ⟨List.nodup_nil, fun i e h => by simp at h⟩
  · unfold Lemma.Bytes.MemoDoubled
    rw [hm0, hms]
    exact Lemma.Bytes.doubled_new

end Lemma.Machine
