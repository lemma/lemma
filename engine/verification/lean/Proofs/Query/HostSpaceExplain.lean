module
public import Proofs.Query.HostSpaceChecked

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {s : InferenceLayout} {a : StrictAbi s} {t : TableAbi} {pending dense entry : Usize}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {memo : outcome.Memo}
    {es : List Entry} {state : M} {prior : List Event} {root : outcome.Place} {π : Place}

open Lemma.Machine

/-- Replay and total evaluation use the same stack, memo and step
    continuation laws. Only the two output vectors are specific to replay. -/
theorem explanationHost {word key place : Usize}
    (access : Lemma.Machine.TotalStorage host m live word key place)
    (here : live state prior) (paid : Passed m prior)
    (output : QueryVector outcome.Explained host m live entry) (size : entry.val ≤ 56)
    (ids : QueryVector Usize host m live word) :
    ExplanationHost host (m.after prior) state (visitLive live prior) word entry :=
  ⟨access.visit here paid,(ids.after prior).fresh,(output.after prior).fresh,
    access.wordSize,size⟩

theorem PendingLayout.visitRoom {W : Nat} (native : PendingLayout host)
    (bound : machineWork c es ≤ W)
    (bytes : stepBytes es W < 2 ^ (m.bits - 1)) : VisitRoom host m state c es W := by
  refine ⟨bound,?_,stepBytes_sufficient bytes,fun _ observed => native _ _ _ _ observed.layout⟩
  have cap := (max_lt_iff.mp (max_lt_iff.mp (max_lt_iff.mp (max_lt_iff.mp bytes).2).2).2).1
  have exponent : 2 ^ (m.bits - 1) ≤ (2 : Nat) ^ m.bits :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  omega

/-- Replay continues the actual history, including both output vectors.
    With the stated byte bound, every failure names a refused request. -/
theorem StrictVectors.explain (v : StrictVectors host m live a) (tables : TableVectors v.strict t)
    (passes : ∀ {state xs}, live state xs → Passed m xs) (layout : ForwardLayout v.strict)
    (indices : IndexLive m live) (stack : QueryVector stacks.Pending host m live pending)
    (native : PendingLayout host)
    (entries : QueryVector outcome.Entry host m live dense) (size : dense.val ≤ 32)
    (reads : QueryVector (alloc.vec.Vec outcome.Place) host m live s.row)
    (output : QueryVector outcome.Explained host m live entry) (outputSize : entry.val ≤ 56)
    (here : live state prior) (env : AnswerEnv ctx heap c memo es)
    (allEntries : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i)
    (rep : PlaceRep ctx.program.exprs.nodes.val heap root π) (member : HasEntry es π)
    (bytes : stepBytes es (heap.cells.val.length + machineWork c es) < 2 ^ (m.bits - 1)) :
    ∃ r replay, eval.try_explain host ctx heap memo root state = ok (r,replay) ∧
      HeapExtends heap replay ∧ WfHeap ctx.program.exprs.nodes.val replay ∧
      match r with
      | .Err reason => TotalRefused m prior reason
      | .Ok xs => ExplanationOk host (m.after prior) state (visitLive live prior)
          s.word.val entry.val ctx c memo es π replay xs := by
  let access := v.total tables passes layout indices stack entries size reads
  have checkedHost := explanationHost access here (passes here) output outputSize
    v.heapStorage.words
  obtain ⟨_,_,_,_,checked⟩ := spec_imp_exists
    (explain_answer stepRefines stepCursor_proof determinism env allEntries rep member)
  obtain ⟨r,replay,call,ext,wf,result⟩ := checked checkedHost v.width
  refine ⟨r,replay,call,ext,wf,?_⟩
  cases r with
  | Ok xs => exact result
  | Err reason =>
    have room : VisitRoom host (m.after prior) state c es
        (heap.cells.val.length + machineWork c es) :=
      native.visitRoom (Nat.le_add_left _ _) bytes
    rcases result with stop | stop
    · obtain ⟨kind,before,n,deny⟩ := stop.refused v.width room
      exact ⟨kind,_,n,List.prefix_append prior before,deny⟩
    obtain ⟨_,_,_,_,_,hist,count,_,failure⟩ := stop
    have work := (Nat.mul_le_mul_left 64 room.bound).trans_lt room.fits
    obtain ⟨kind,before,n,after,split,denied⟩ := failure.denied hist.passed
      (explanationOutput_layout m.positive work count checkedHost.wordSize checkedHost.entrySize)
    exact ⟨kind,_,n,List.prefix_append prior _,denied⟩

end Lemma.Ir.Execution
