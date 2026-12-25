module
public import Proofs.Bounds.CheckedSpace

/-! Composition at the public evaluator. The stack that finished the
root call supplies the state for dependency preparation. The host can
distinguish requests by their entire prefix, including intake. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom PathsSpec Lemma.Machine Lemma.eval

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {s : InferenceLayout} {a : StrictAbi s} {t : TableAbi} {pending : Usize}
    {abi : DependencyAbi} {ctx : context.Ctx} {h : heap.Heap} {c : Ctx}
    {state : M} {prior : List Event}

/-- Both byte tests use the input heap, before any evaluation. An intake
or root refusal is a refusal after the original prefix. Success preserves
the evaluation law and the continuation for query, required and explanation. -/
theorem StrictVectors.checked_answer (v : StrictVectors host m live a) (tables : TableVectors v.strict t)
    (passes : ∀ {state xs}, live state xs → Passed m xs) (layout : ForwardLayout v.strict)
    (indices : IndexLive m live) (stack : QueryVector stacks.Pending host m live pending)
    (native : PendingLayout host)
    (q : DependencyVectors (tables.machine v.width passes layout) abi)
    (dense : abi.dense.val ≤ 32) (rows : abi.row = s.row)
    (here : live state prior)
    (rep : CtxRep ctx h c) (wf : WfCtx ctx h) (paths : RequestPaths h)
    (fits : c.Fits) (precision : c.δ = δRust) (setup : Setup c c.ann)
    (bytes : programStepBytes c.prog (initialBound c h.cells.val.length) < 2 ^ (m.bits - 1))
    (resume : programStepBytes c.prog (initialBound c (evalCellBound c h.cells.val.length)) <
      2 ^ (m.bits - 1)) :
    eval.try_intake host ctx h state ⦃ r => match r.1 with
      | .Err reason => IntakeStop v.intake state prior r.2 reason ∧ TotalRefused m prior reason
      | .Ok accepted => accepted = true ∧ ∃ writes,
        IntakeHistory v.intake state prior r.2 (prior ++ writes) ∧
        PathWrites h.cells.val.length writes ∧ Addressable m.bits writes ∧
        eval.try_eval_with_roots host ctx h r.2 ⦃ u => match u.1 with
          | .Err reason => TotalRefused m (prior ++ writes) reason ∧ TotalRefused m prior reason
          | .Ok (memo,roots) => ∃ (slots : RootBuffers), ∃ n next,
            slots.At host m live r.2 (prior ++ writes) h (rootMembers c) ∧
            ctx.root_count = ok n ∧ n.val = rootMembers c ∧
            h.try_root_space host n r.2 = ok (.Ok (),h,next) ∧
            let history := prior ++ writes ++ slots.events h (rootMembers c)
            live next history ∧ Passed m history ∧
            EvaluatedAt host m live next history ctx h c memo roots u.2 ∧
            ∃ first final visits, stacks.PlaceStack.new = ok first ∧
              eval.evaluate_roots (stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host)
                ctx h ⟨first,next⟩ = ok (.Ok (memo,roots),u.2,final) ∧
              StackHistory host (m.after history) next false final.host final.stack visits ∧
              live final.host (history ++ visits) ∧ Passed m (history ++ visits) ∧
              CheckedFrom (tables.machine v.width passes layout) abi s.word final.host (history ++ visits)
                ctx u.2 c (evalCellBound c h.cells.val.length - (c.requestCost + c.requestPaths)) ⦄ ⦄ := by
  refine spec_mono (v.eval_bounded tables passes layout indices stack native q.entries dense
    here rep wf paths fits precision setup bytes) ?_
  rintro ⟨decision,input⟩ post
  cases decision with
  | Err => exact post
  | Ok accepted =>
    obtain ⟨valid,writes,hist,tracked,paid,run⟩ := post
    refine ⟨valid,writes,hist,tracked,paid,spec_mono run ?_⟩
    rintro ⟨result,out⟩ outcome
    cases result with
    | Err reason =>
      change TotalRefused m (prior ++ writes) reason at outcome
      exact ⟨outcome,outcome.earlier (List.prefix_append _ _)⟩
    | Ok answer =>
      obtain ⟨memo,roots⟩ := answer
      obtain ⟨slots,n,next,atSlots,count,amount,reserve,active,granted,evaluated⟩ := outcome
      exact ⟨slots,n,next,atSlots,count,amount,reserve,active,granted,evaluated,
        v.checked_after_eval tables passes layout indices stack native q dense rows evaluated resume⟩

end Lemma.Ir.Execution
