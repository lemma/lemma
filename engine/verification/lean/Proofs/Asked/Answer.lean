module
public import Proofs.Asked.Machine
public import Proofs.Bounds.CheckedAnswer
public import Proofs.Bounds.CheckedGrants

/-! The checked calls, with every refusal named by a call that the host answers with `false`.

`checked_answer` and `checked_with_retained` (`Proofs/Bounds`) hold for the machine `asked` of
`Proofs/Asked/Machine.lean`. The statements here are read from them: the premises are the vector
contracts of the host for its own machine, and a stop is a `RefusedCall`. Completion asks only
that the host refuses no growth at a state that its calls reach. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom PathsSpec Lemma.Machine Lemma.eval QueryContract

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {s : InferenceLayout} {a : StrictAbi s} {t : TableAbi} {pending : Usize}
    {abi : DependencyAbi} {ctx : context.Ctx} {h : heap.Heap} {c : Ctx}
    {start state : M} {prior from' : List Event} {retained : Nat}

/-- `total` from the state `state` with the history `from'`, and then `required`, `query` or `explain`
from the state that `total` leaves. `start` and `prior` are the state and the history from which
the calls of the host are counted. Each call gives its result, or it stops at a call that the host
answers with `false` (`RefusedCall`). -/
def AnswersOrRefused (b : DependencyMachine host m live) (abi : DependencyAbi) (start : M)
    (prior : List Event) (state : M) (from' : List Event) (ctx : context.Ctx) (heap : heap.Heap)
    (c : Ctx) (retained : Nat) : Prop :=
  eval.try_total host ctx heap state ⦃ r => match r.1 with
    | .Err reason => RefusedCall host m live start prior reason
    | .Ok memo => TotalResult ctx r.2 c memo heap ∧
      ∃ next history, eval.total_with_host host ctx heap state = ok (.Ok (memo,next),r.2) ∧
        from' <+: history ∧ Reached host m start prior next history ∧ live next history ∧
        ∃ entries, TotalLaw c entries ∧ ∀ pi π,
          PlaceRep ctx.program.exprs.nodes.val r.2 pi π → HasEntry entries π →
          (requiredBytesBound abi c π retained < 2 ^ (m.bits - 1) →
            eval.query.try_required host ctx r.2 memo pi next ⦃ u =>
              (∃ keys last, u.1 = .Ok keys ∧ RequiredGood c π u.2.1 keys ∧
                Reached host m start prior u.2.2 last ∧ live u.2.2 last) ∨
              ∃ reason, u.1 = .Err reason ∧ RefusedCall host m live start prior reason ⦄) ∧
          (∀ {g : GraphAbi} {i : InferenceLayout},
            GraphVectors b g → MeasureVectors b g i → i.Native →
            queryBytesBound abi g c π retained < 2 ^ (m.bits - 1) →
            eval.query.try_query host ctx r.2 memo pi next ⦃ u =>
              (∃ keys last, u.1 = .Ok keys ∧ QueryGood c π keys ∧
                Reached host m start prior u.2.2 last ∧ live u.2.2 last) ∨
              ∃ reason, u.1 = .Err reason ∧ RefusedCall host m live start prior reason ⦄) ∧
          (∀ {entry : Usize}, QueryVector outcome.Explained host m live entry → entry.val ≤ 56 →
            replayBytesBound c retained < 2 ^ (m.bits - 1) →
            ∃ u replay, eval.try_explain host ctx r.2 memo pi next = ok (u,replay) ∧
              HeapExtends r.2 replay ∧ WfHeap ctx.program.exprs.nodes.val replay ∧
              match u with
              | .Err reason => RefusedCall host m live start prior reason
              | .Ok xs => ∃ explained,
                  List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val replay) xs.val explained ∧
                  ExplainLaw c π explained ∧ explained.Sublist entries) ⦄

/-- A stop of `query` or `required` for the machine `asked` is a refused call of the host. -/
theorem refused_growth (passes : ∀ {s xs}, live s xs → Passed m xs)
    {history writes : List Event} {reason : storage.Stop} (paid : Passed m history)
    (kind : reason = .Refused)
    (stop : GrowthStop (asked host m live start prior) (history ++ writes) reason) :
    RefusedCall host m live start prior reason := by
  subst kind
  have failed : ∃ bytes, ResourceFailureAt (asked host m live start prior) (history ++ writes)
      (.refused bytes) := stop
  obtain ⟨bytes,failure⟩ := failed
  exact refused_call passes (from' := history) ⟨rfl,
    ExplainFailure.first_refused (asked_passed paid) ⟨writes,.refused bytes,failure,trivial⟩⟩

/-- The statement of `CheckedFrom` for the machine `asked`, said of the host and its own
machine. -/
theorem CheckedFrom.refused {v : StrictVectors host m live a} {tables : TableVectors v.strict t}
    (passes : ∀ {s xs}, live s xs → Passed m xs) (layout : ForwardLayout v.strict)
    (paidAsked : ∀ {s xs}, askedLive host m live start prior s xs →
      Passed (asked host m live start prior) xs)
    (checked : CheckedFrom ((TableVectors.asked (start := start) (prior := prior) tables).machine
      v.width paidAsked layout.asked) abi s.word state from' ctx h c retained) :
    AnswersOrRefused (tables.machine v.width passes layout) abi start prior state from' ctx h c
      retained := by
  refine spec_mono checked ?_
  rintro ⟨result,out⟩ post
  cases result with
  | Err reason => exact refused_call passes post
  | Ok memo =>
    obtain ⟨answer,next,history,run,pre,active,_,_,entries,law,access⟩ := post
    have paid := passes active.1
    refine ⟨answer,next,history,run,pre,active.2,active.1,entries,law,?_⟩
    intro pi π rep found
    obtain ⟨required,query,explain⟩ := access pi π rep found
    refine ⟨fun fit => spec_mono (required fit) ?_,
      fun graph measure native fit =>
        spec_mono (query (graph.asked rfl rfl rfl) (measure.asked rfl rfl) native fit) ?_,?_⟩
    · rintro u ⟨writes,_,⟨here,_,keys,eq,good⟩ | ⟨eq,stop,_⟩⟩
      · exact .inl ⟨keys,_,eq,good,here.2,here.1⟩
      · exact .inr ⟨_,eq,refused_growth passes paid rfl stop⟩
    · rintro u ⟨writes,_,⟨here,_,keys,eq,good⟩ | ⟨eq,stop,_⟩⟩
      · exact .inl ⟨keys,_,eq,good,here.2,here.1⟩
      · exact .inr ⟨_,eq,refused_growth passes paid rfl stop⟩
    · intro entry output size fit
      obtain ⟨u,replay,call,ext,wf,post⟩ := explain output.asked size fit
      refine ⟨u,replay,call,ext,wf,?_⟩
      cases u with
      | Err reason => exact refused_call passes post
      | Ok xs => exact post.2.2.1

/-- **`total` and the three calls after it: the result, or a call that the host refused.** The
premises are those of `StrictVectors.checked_with_retained`. -/
theorem StrictVectors.answers_or_refused (v : StrictVectors host m live a)
    (tables : TableVectors v.strict t)
    (passes : ∀ {state xs}, live state xs → Passed m xs) (layout : ForwardLayout v.strict)
    (indices : IndexLive m live) (stack : QueryVector stacks.Pending host m live pending)
    (native : PendingLayout host)
    (q : DependencyVectors (tables.machine v.width passes layout) abi)
    (dense : abi.dense.val ≤ 32) (rows : abi.row = s.row)
    (here : live state from') (reached : Reached host m start prior state from')
    (hrep : CtxRep ctx h c) (hwf : WfCtx ctx h) (small : CellsSmall h)
    (fits : c.Fits) (precision : c.δ = δRust) (setup : Setup c c.ann)
    (covers : h.cells.val.length - (c.requestCost + c.requestPaths) ≤ retained)
    (bytes : programStepBytes c.prog (machineBound c + retained) < 2 ^ (m.bits - 1)) :
    AnswersOrRefused (tables.machine v.width passes layout) abi start prior state from' ctx h c
      retained :=
  CheckedFrom.refused passes layout (fun active => asked_passed (passes active.1))
    ((v.asked (start := start) (prior := prior)).checked_with_retained tables.asked
      (fun active => asked_passed (passes active.1)) layout.asked indices.asked stack.asked native
      (q.asked rfl) dense rows ⟨here,reached⟩ hrep hwf small fits precision setup covers bytes)

/-- **The whole answer: intake, evaluation, and the calls after it.** Each gives its result or stops
at a call that the host answers with `false`. The premises are those of
`StrictVectors.checked_answer`. -/
theorem StrictVectors.answer_or_refused (v : StrictVectors host m live a)
    (tables : TableVectors v.strict t)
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
      | .Err reason => RefusedCall host m live state prior reason
      | .Ok accepted => accepted = true ∧
        eval.try_eval_with_roots host ctx h r.2 ⦃ u => match u.1 with
          | .Err reason => RefusedCall host m live state prior reason
          | .Ok (memo,roots) => HeapExtends h u.2 ∧
            (∃ entries ps, AnswerEnv ctx u.2 c memo entries ∧ EvalLaw c entries ∧
              List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val u.2) roots.val ps ∧
              ∀ π, c.RootPlace π ↔ π ∈ ps) ∧
            ∃ last history, AnswersOrRefused (tables.machine v.width passes layout) abi state prior
              last history ctx u.2 c
              (evalCellBound c h.cells.val.length - (c.requestCost + c.requestPaths)) ⦄ ⦄ := by
  refine spec_mono ((v.asked (start := state) (prior := prior)).checked_answer tables.asked
    (fun active => asked_passed (passes active.1)) layout.asked indices.asked stack.asked native
    (q.asked rfl) dense rows ⟨here,.start⟩ rep wf paths fits precision setup bytes resume) ?_
  rintro ⟨decision,input⟩ post
  cases decision with
  | Err reason => exact refused_call passes post.2
  | Ok accepted =>
    obtain ⟨valid,writes,_,_,_,run⟩ := post
    refine ⟨valid,spec_mono run ?_⟩
    rintro ⟨result,out⟩ outcome
    cases result with
    | Err reason => exact refused_call passes outcome.2
    | Ok answer =>
      obtain ⟨memo,roots⟩ := answer
      obtain ⟨_,_,_,_,_,_,_,_,_,evaluated,_,final,visits,_,_,_,_,_,rest⟩ := outcome
      obtain ⟨_,_,ext,entries,ps,_,env,law,places,all⟩ := evaluated
      exact ⟨ext,⟨entries,ps,env,law,places,all⟩,final.host,_,
        CheckedFrom.refused passes layout _ rest⟩

/-- **Completion.** When the host refuses no growth at a live state that its calls reach, no call
stops. The premise is about growths above the capacity that the host reports, below half of the
address space, at those states only. -/
theorem RefusedCall.excluded {reason : storage.Stop}
    (grants : ∀ s history bytes, Reached host m start prior s history → live s history →
      ¬ Denies host m s bytes) :
    ¬ RefusedCall host m live start prior reason :=
  fun ⟨_,s,before,bytes,reached,here,_,call,_⟩ => grants s before bytes reached here call

/-- **Completion of `total` and the calls after it.** When the host refuses no growth at a live
state that its calls reach, `total`, `required`, `query` and `explain` return their results, within
the byte bounds of `AnswersOrRefused`. -/
theorem AnswersOrRefused.completes {b : DependencyMachine host m live}
    (answers : AnswersOrRefused b abi start prior state from' ctx h c retained)
    (grants : ∀ s history bytes, Reached host m start prior s history → live s history →
      ¬ Denies host m s bytes) :
    ∃ memo out next history, eval.try_total host ctx h state = ok (.Ok memo,out) ∧
      TotalResult ctx out c memo h ∧
      eval.total_with_host host ctx h state = ok (.Ok (memo,next),out) ∧
      from' <+: history ∧ live next history ∧
      ∃ entries, TotalLaw c entries ∧ ∀ pi π,
        PlaceRep ctx.program.exprs.nodes.val out pi π → HasEntry entries π →
        (requiredBytesBound abi c π retained < 2 ^ (m.bits - 1) →
          ∃ keys heap last, eval.query.try_required host ctx out memo pi next = ok (.Ok keys,heap,last) ∧
            RequiredGood c π heap keys) ∧
        (∀ {g : GraphAbi} {i : InferenceLayout},
          GraphVectors b g → MeasureVectors b g i → i.Native →
          queryBytesBound abi g c π retained < 2 ^ (m.bits - 1) →
          ∃ keys heap last, eval.query.try_query host ctx out memo pi next = ok (.Ok keys,heap,last) ∧
            QueryGood c π keys) ∧
        (∀ {entry : Usize}, QueryVector outcome.Explained host m live entry → entry.val ≤ 56 →
          replayBytesBound c retained < 2 ^ (m.bits - 1) →
          ∃ xs replay explained, eval.try_explain host ctx out memo pi next = ok (.Ok xs,replay) ∧
            List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val replay) xs.val explained ∧
            ExplainLaw c π explained ∧ explained.Sublist entries) := by
  obtain ⟨⟨result,out⟩,call,post⟩ := spec_imp_exists answers
  cases result with
  | Err reason => exact absurd post (RefusedCall.excluded grants)
  | Ok memo =>
    obtain ⟨answer,next,history,run,pre,_,active,entries,law,access⟩ := post
    refine ⟨memo,out,next,history,call,answer,run,pre,active,entries,law,?_⟩
    intro pi π rep found
    obtain ⟨required,query,explain⟩ := access pi π rep found
    refine ⟨fun fit => ?_,fun graph measure native fit => ?_,fun output size fit => ?_⟩
    · obtain ⟨⟨r,heap,last⟩,exec,⟨keys,_,eq,good,_⟩ | ⟨_,_,refused⟩⟩ := spec_imp_exists (required fit)
      · change r = .Ok keys at eq
        exact ⟨keys,heap,last,eq ▸ exec,good⟩
      · exact absurd refused (RefusedCall.excluded grants)
    · obtain ⟨⟨r,heap,last⟩,exec,⟨keys,_,eq,good,_⟩ | ⟨_,_,refused⟩⟩ :=
        spec_imp_exists (query graph measure native fit)
      · change r = .Ok keys at eq
        exact ⟨keys,heap,last,eq ▸ exec,good⟩
      · exact absurd refused (RefusedCall.excluded grants)
    · obtain ⟨u,replay,exec,_,_,post⟩ := explain output size fit
      cases u with
      | Err reason => exact absurd post (RefusedCall.excluded grants)
      | Ok xs =>
        obtain ⟨explained,rep,law,part⟩ := post
        exact ⟨xs,replay,explained,exec,rep,law,part⟩

/-- **`total` at every size.** With no premise on bytes or on the work of the answer the checked
`total` returns, and a stop for a refusal is a call that the host answers with `false`. -/
theorem StrictVectors.total_refused_call (v : StrictVectors host m live a)
    (tables : TableVectors v.strict t)
    (passes : ∀ {state xs}, live state xs → Passed m xs) (layout : ForwardLayout v.strict)
    (indices : IndexLive m live) (stack : QueryVector stacks.Pending host m live pending)
    (q : DependencyVectors (tables.machine v.width passes layout) abi)
    (dense : abi.dense.val ≤ 32) (rows : abi.row = s.row) (here : live state prior)
    (hrep : CtxRep ctx h c) (hwf : WfCtx ctx h) (small : CellsSmall h)
    (fits : c.Fits) (precision : c.δ = δRust) (setup : Setup c c.ann) :
    ∃ r out, eval.try_total host ctx h state = ok (r,out) ∧ match r with
      | .Err reason => reason = .Refused → RefusedCall host m live state prior reason
      | .Ok memo => TotalResult ctx out c memo h := by
  obtain ⟨T,law⟩ := setup.structural.total
  let w := v.asked (start := state) (prior := prior)
  have valid : ∀ {st xs}, askedLive host m live state prior st xs →
      Passed (Execution.asked host m live state prior) xs := fun active => asked_passed (passes active.1)
  have entries := q.entries.asked (start := state) (prior := prior)
  let access := w.total tables.asked valid layout.asked indices.asked stack.asked entries dense
    (rows ▸ q.headers.asked)
  obtain ⟨⟨r,out⟩,call,post⟩ := spec_imp_exists (checked_total_resume stepRefines stepCursor_proof
    determinism access w.heapStorage.frames entries.fresh v.width ⟨here,.start⟩ (valid ⟨here,.start⟩)
    hrep hwf small fits precision setup law)
  refine ⟨r,out,call,?_⟩
  cases r with
  | Ok memo => exact post.1
  | Err reason =>
    intro kind
    subst kind
    rcases post.1 with limit | failed
    · exact absurd limit.1 (by intro eq; cases eq)
    · exact refused_call passes ⟨rfl,failed.first_refused (valid ⟨here,.start⟩)⟩

end Lemma.Ir.Execution
