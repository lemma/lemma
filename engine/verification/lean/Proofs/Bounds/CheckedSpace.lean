module
public import Proofs.Bounds.EvaluationRun
public import Proofs.Query.HostSpaceExplain
public import Proofs.PlacedLaw

/-! Continuations on the same live state and allocation history returned by
    the total call. Every byte allowance is independent of the memo. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval Lemma.Machine QueryContract

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {s : InferenceLayout} {a : StrictAbi s} {t : TableAbi} {pending : Usize}
    {abi : DependencyAbi} {ctx : context.Ctx} {start h : heap.Heap} {c : Ctx}
    {es : List Entry} {state : M} {prior : List Event} {memo : outcome.Memo}

/-- The memo's heap remains allocated for the duration of a replay. -/
noncomputable def replayBytesBound (c : Ctx) (retained : Nat := 0) : Nat :=
  programStepBytes c.prog (answerBound c + retained + machineBound c)

private theorem within_program {used limit : Nat} (setup : Setup c c.ann)
    (law : TotalLaw c es) (cost : machineWork c es ≤ used) (size : used ≤ limit) :
    stepBytes es used ≤ programStepBytes c.prog limit := by
  refine le_trans ?_ (programStepBytes_sufficient setup law (cost.trans size))
  unfold stepBytes byteLimit
  exact max_le_max le_rfl (max_le_max (Nat.mul_le_mul_right _ (max_le_max le_rfl
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ size) _))) (max_le_max
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ size) _))
    (max_le_max (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ size) _))
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_right size _) _)))))

theorem replay_storage_bound {retained : Nat} (setup : Setup c c.ann) (law : TotalLaw c es)
    (cells : h.cells.val.length ≤ totalWork c + retained) :
    stepBytes es (h.cells.val.length + machineWork c es) ≤ replayBytesBound c retained := by
  have work := total_bound setup law
  have cap := cells.trans (Nat.add_le_add_right (inherited_bound setup) retained)
  have size := Nat.add_le_add cap work
  exact within_program setup law (Nat.le_add_left _ _) size

/-- All three continuations start at the actual successful total evaluation.
    The allowance for retained cells is independent of the returned heap. -/
abbrev CheckedFrom (b : DependencyMachine host m live) (abi : DependencyAbi) (word : Usize)
    (state : M) (prior : List Event) (ctx : context.Ctx) (start : heap.Heap) (c : Ctx)
    (retained : Nat) : Prop :=
    eval.try_total host ctx start state ⦃ r => match r.1 with
      | .Err reason => TotalRefused m prior reason
      | .Ok memo => TotalResult ctx r.2 c memo start ∧
        ∃ next history, eval.total_with_host host ctx start state = ok (.Ok (memo,next),r.2) ∧
          prior <+: history ∧ live next history ∧ Passed m history ∧
          r.2.cells.val.length ≤ answerBound c + retained ∧
          ∃ entries, TotalLaw c entries ∧ ∀ pi π,
            PlaceRep ctx.program.exprs.nodes.val r.2 pi π → HasEntry entries π →
            (requiredBytesBound abi c π retained < 2 ^ (m.bits - 1) →
              eval.query.try_required host ctx r.2 memo pi next ⦃ u =>
                ∃ writes, Addressable m.bits writes ∧
                  ((live u.2.2 (history ++ writes) ∧ Passed m (history ++ writes) ∧
                    ∃ keys, u.1 = .Ok keys ∧ RequiredGood c π u.2.1 keys) ∨
                   (u.1 = .Err .Refused ∧ GrowthStop m (history ++ writes) .Refused ∧
                    ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
                      m.grants (history ++ before) bytes = false)) ⦄) ∧
            (∀ {g : GraphAbi} {i : InferenceLayout},
              GraphVectors b g →
              MeasureVectors b g i → i.Native →
              queryBytesBound abi g c π retained < 2 ^ (m.bits - 1) →
              eval.query.try_query host ctx r.2 memo pi next ⦃ u =>
                ∃ writes, Addressable m.bits writes ∧
                  ((live u.2.2 (history ++ writes) ∧ Passed m (history ++ writes) ∧
                    ∃ keys, u.1 = .Ok keys ∧ QueryGood c π keys) ∨
                   (u.1 = .Err .Refused ∧ GrowthStop m (history ++ writes) .Refused ∧
                    ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
                      m.grants (history ++ before) bytes = false)) ⦄) ∧
            (∀ {entry : Usize}, QueryVector outcome.Explained host m live entry → entry.val ≤ 56 →
              replayBytesBound c retained < 2 ^ (m.bits - 1) →
              ∃ u replay, eval.try_explain host ctx r.2 memo pi next = ok (u,replay) ∧
                HeapExtends r.2 replay ∧ WfHeap ctx.program.exprs.nodes.val replay ∧
                match u with
                | .Err reason => TotalRefused m history reason
                | .Ok xs => ExplanationOk host (m.after history) next (visitLive live history)
                    word.val entry.val ctx c memo entries π replay xs) ⦄

/-- An actual total evaluation followed by any of the three public calls.
    Their individual tests do not charge for calls the client omits. -/
theorem StrictVectors.checked_with_retained (v : StrictVectors host m live a) (tables : TableVectors v.strict t)
    (passes : ∀ {state xs}, live state xs → Passed m xs) (layout : ForwardLayout v.strict)
    (indices : IndexLive m live) (stack : QueryVector stacks.Pending host m live pending)
    (native : PendingLayout host)
    (q : DependencyVectors (tables.machine v.width passes layout) abi)
    (dense : abi.dense.val ≤ 32) (rows : abi.row = s.row)
    (here : live state prior)
    (hrep : CtxRep ctx start c) (hwf : WfCtx ctx start) (small : CellsSmall start)
    (fits : c.Fits) (precision : c.δ = δRust) (setup : Setup c c.ann)
    {retained : Nat} (covers : start.cells.val.length - (c.requestCost + c.requestPaths) ≤ retained)
    (bytes : programStepBytes c.prog (machineBound c + retained) < 2 ^ (m.bits - 1)) :
    CheckedFrom (tables.machine v.width passes layout) abi s.word state prior ctx start c retained := by
  obtain ⟨es,law⟩ := setup.structural.total
  have room : stepBytes es (workFromCells c es start.cells.val.length) < 2 ^ (m.bits - 1) :=
    (within_program setup law (Nat.le_add_right _ _)
      (Nat.add_le_add (total_bound setup law) covers)).trans_lt bytes
  unfold CheckedFrom
  refine spec_mono (v.checked tables passes layout indices stack native q dense rows here
    hrep hwf small fits precision setup law room) ?_
  rintro ⟨answer,out⟩ result
  cases answer with
  | Err => exact result.2
  | Ok memo =>
    obtain ⟨total,continuation,_⟩ := result
    obtain ⟨next,history,call,pre,alive,paid,cells,entries,valid,inputs⟩ :=
      checked_dependencies total continuation
    have upper := cells.trans (Nat.add_le_add_left covers _)
    refine ⟨total,next,history,call,pre,alive,paid,
      upper.trans (Nat.add_le_add_right (inherited_bound setup) retained),entries,valid,?_⟩
    intro pi π rep found
    have input := inputs pi π rep found
    refine ⟨fun fit => q.required_after_total v.idHeaders.fresh input upper
      ((required_storage_bound setup abi π retained).trans_lt fit) alive paid,
      fun graph measure nat fit => q.query_after_total graph measure nat input upper
        ((query_storage_bound setup abi _ π retained).trans_lt fit) alive paid,?_⟩
    intro entry output size fit
    obtain ⟨_,env,_⟩ := total.result
    have validEnv : AnswerEnv ctx out c memo entries := ⟨input.rep,input.wf,fits,precision,
      setup,input.memo,valid.1,input.small,env.2.2.2.2.2.2.2.2⟩
    exact v.explain tables passes layout indices stack native q.entries dense
      (rows ▸ q.headers) output size alive validEnv valid.placedIn rep found
      ((replay_storage_bound setup valid upper).trans_lt fit)

theorem StrictVectors.checked_bounded (v : StrictVectors host m live a) (tables : TableVectors v.strict t)
    (passes : ∀ {state xs}, live state xs → Passed m xs) (layout : ForwardLayout v.strict)
    (indices : IndexLive m live) (stack : QueryVector stacks.Pending host m live pending)
    (native : PendingLayout host)
    (q : DependencyVectors (tables.machine v.width passes layout) abi)
    (dense : abi.dense.val ≤ 32) (rows : abi.row = s.row)
    (here : live state prior)
    (hrep : CtxRep ctx start c) (hwf : WfCtx ctx start) (small : CellsSmall start)
    (fits : c.Fits) (precision : c.δ = δRust) (setup : Setup c c.ann)
    (bytes : programStepBytes c.prog (initialBound c start.cells.val.length) < 2 ^ (m.bits - 1)) :
    CheckedFrom (tables.machine v.width passes layout) abi s.word state prior ctx start c
      (start.cells.val.length - (c.requestCost + c.requestPaths)) :=
  v.checked_with_retained tables passes layout indices stack native q dense rows here
    hrep hwf small fits precision setup le_rfl bytes

/-- Resume from the actual terminal stack of root evaluation. The byte
    test for total, and the allowances in each continuation, are stated
    using only the heap that existed before root evaluation. -/
theorem StrictVectors.checked_after_eval (v : StrictVectors host m live a) (tables : TableVectors v.strict t)
    (passes : ∀ {state xs}, live state xs → Passed m xs) (layout : ForwardLayout v.strict)
    (indices : IndexLive m live) (stack : QueryVector stacks.Pending host m live pending)
    (native : PendingLayout host)
    (q : DependencyVectors (tables.machine v.width passes layout) abi)
    (dense : abi.dense.val ≤ 32) (rows : abi.row = s.row)
    {roots : alloc.vec.Vec outcome.Place}
    (evaluated : EvaluatedAt host m live state prior ctx start c memo roots h)
    (bytes : programStepBytes c.prog (initialBound c (evalCellBound c start.cells.val.length)) <
      2 ^ (m.bits - 1)) :
    let retained := evalCellBound c start.cells.val.length - (c.requestCost + c.requestPaths)
    ∃ first final visits, stacks.PlaceStack.new = ok first ∧
      eval.evaluate_roots (stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host)
        ctx start ⟨first,state⟩ = ok (.Ok (memo,roots),h,final) ∧
      StackHistory host (m.after prior) state false final.host final.stack visits ∧
      live final.host (prior ++ visits) ∧ Passed m (prior ++ visits) ∧
      CheckedFrom (tables.machine v.width passes layout) abi s.word final.host (prior ++ visits)
        ctx h c retained := by
  obtain ⟨⟨first,final,visits,new,run,hist,here,paid⟩,le,_,_,_,_,env,_⟩ := evaluated
  obtain ⟨rep,wf,fits,precision,setup,_,_,small,_⟩ := env
  exact ⟨first,final,visits,new,run,hist,here,paid,
    v.checked_with_retained tables passes layout indices stack native q dense rows here
      rep wf small fits precision setup (Nat.sub_le_sub_right le _) bytes⟩

end Lemma.Ir.Execution
