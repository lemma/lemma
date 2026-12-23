module
public import Proofs.Steps.KeyedRaiseAll
public import Proofs.Steps.KeyedReqs

/-! The callbacks of the diagnostic loop. A denied cell write leaves the
incoming heap intact. A denied merge may retain an already interned cause. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Link Lemma.Link.Lists Lemma.Ir

namespace Lemma.Proofs

abbrev IssueCall (M : Type) :=
  Result (core.result.Result Usize eval.storage.Stop × M × eval.heap.Heap)

def Issued {M : Type} (live : M → Prop) (stop : eval.storage.Stop → Prop)
    (call : IssueCall M) (h : eval.heap.Heap) (x : Usize) (out : eval.heap.Heap) : Prop :=
  ∃ next, (call = ok (.Ok x,next,out) ∧ live next) ∨
    ∃ reason, call = ok (.Err reason,next,h) ∧ stop reason

structure IssueHost (M : Type) (ctx : eval.context.Ctx) (base : eval.heap.Heap)
    (frame : Usize) (bound values : Nat) where
  table : eval.table.IndexBuffer M
  issues : eval.keyed.IssueBuffer M
  live : M → Prop
  stop : eval.storage.Stop → Prop
  owner : ∀ {s x out}, live s → eval.outcomes.subject ctx base frame = ok (x,out) →
    Issued live stop (issues.owner s base ctx frame) base x out
  start : ∀ {s t}, live s → eval.table.KeyTable.new = ok t →
    ∃ next, (table.index s = ok (.Ok t,next) ∧ live next) ∨
      ∃ reason, table.index s = ok (.Err reason,next) ∧ stop reason
  empty : ∀ {s x out owner v} {h : eval.heap.Heap}, live s →
    WfHeap ctx.program.exprs.nodes.val h → h.cells.val.length ≤ bound →
    h.intern (.Source owner (.KeyContainsValue v)) = ok (x,out) →
    Issued live stop (issues.empty_key s h owner v) h x out
  duplicate : ∀ {s x out owner} {key : Slice Usize} {h : eval.heap.Heap}, live s →
    WfHeap ctx.program.exprs.nodes.val h → h.cells.val.length ≤ bound →
    key.val.length ≤ values → h.intern (.Source owner (.KeysDistinct key)) = ok (x,out) →
    Issued live stop (issues.duplicate_key s h owner key) h x out
  keep : ∀ {s seen x} {h : eval.heap.Heap} {ids : alloc.vec.Vec Usize}, live s →
    WfHeap ctx.program.exprs.nodes.val h → h.cells.val.length ≤ bound →
    h.cells.val.length + 2 ≤ Usize.max → S1Pool h.cells.val x →
    S1Seen seen ids.val → ids.val.Nodup → (∀ y ∈ ids.val, S1Pool h.cells.val y) →
    let call := eval.outcomes.merge_sources table ids seen
      (Array.to_slice (Array.make 1#usize [x])) s
    ∃ next dst index,
      (call = ok (.Ok (),dst,index,next) ∧ live next ∧ S1Seen index dst.val ∧
        dst.val = S1Keep ids.val x) ∨
      ∃ reason, call = ok (.Err reason,dst,index,next) ∧ stop reason
  finish : ∀ {s x out} {ids : Slice Usize} {h : eval.heap.Heap}, live s →
    WfHeap ctx.program.exprs.nodes.val h → h.cells.val.length ≤ bound →
    ids.val ≠ [] → ids.val.length ≤ values → h.intern (.Violation ids) = ok (x,out) →
    Issued live stop (issues.violation s h ids) h x out

namespace IssueHost

open plan.occurrences.Direct.Insts

def direct (ctx : eval.context.Ctx) (base : eval.heap.Heap) (frame : Usize) (bound values : Nat) :
    IssueHost Unit ctx base frame bound values where
  table := directSources
  issues := Lemma_irEvalKeyedIssueBuffer
  live := fun _ => True
  stop := fun _ => False
  owner := by
    intro s x out _ call
    exact ⟨s,.inl ⟨by simp [Lemma_irEvalKeyedIssueBuffer.owner,call],trivial⟩⟩
  start := by
    intro s t _ call
    exact ⟨s,.inl ⟨by simp [Lemma_irEvalTableIndexBuffer.index,call],trivial⟩⟩
  empty := by
    intro s x out owner v h _ _ _ call
    exact ⟨s,.inl ⟨by simp [Lemma_irEvalKeyedIssueBuffer.empty_key,call],trivial⟩⟩
  duplicate := by
    intro s x out owner key h _ _ _ _ call
    exact ⟨s,.inl ⟨by simp [Lemma_irEvalKeyedIssueBuffer.duplicate_key,call],trivial⟩⟩
  finish := by
    intro s x out ids h _ _ _ _ _ call
    exact ⟨s,.inl ⟨by simp [Lemma_irEvalKeyedIssueBuffer.violation,call],trivial⟩⟩
  keep := by
    intro s seen x h ids _ wf _ room pool recorded unique sources
    let one := Array.to_slice (Array.make 1#usize [x])
    have single : one.val = [x] := rfl
    obtain ⟨_,call,dst,index,rfl,eq,ready⟩ := spec_imp_exists (s1_all_src_inner wf.1 room
      one (by simpa [single] using pool) ids seen recorded unique sources 0#usize (by simp))
    exact ⟨(),dst,index,.inl ⟨call,trivial,ready,by simpa [single] using eq⟩⟩

end IssueHost
end Lemma.Proofs
