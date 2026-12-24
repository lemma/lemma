module
public import Proofs.Bounds.EvaluationRoom
public import Proofs.StructuralAnswers

/-! The non-tracing evaluator uses the same live machine and exact history
    as dependency preparation. Each stopped call identifies a refused growth. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom PathsSpec Lemma.Machine Lemma.eval

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {s : InferenceLayout} {a : StrictAbi s} {t : TableAbi} {pending dense : Usize}
    {state : M} {prior : List Event} {ctx : context.Ctx} {h : heap.Heap} {c : Ctx}
    {es : List Entry}

/-- The answer budget charges the per-place cells and supplied values
    twice. The evaluator retains at most one copy and keeps the original
    request heap. -/
noncomputable def evalCellBound (c : Ctx) (initial : Nat) : Nat :=
  initial + (answerBound c + 1 - c.requestWork - c.requestCost - 2 * c.requestPaths) / 2

theorem eval_cells_bound (setup : Setup c c.ann) (law : EvalLaw c es) (initial : Nat) :
    initial + rootMembers c + 1 + c.requestPaths + entryRate c es * es.length + supSum c es ≤
      evalCellBound c initial := by
  obtain ⟨_,total⟩ := setup.structural.total
  have cap : Lemma.Machine.answerWork c es ≤ answerBound c :=
    answerWork_le setup total (widths setup total) law.1
      (law.subset total.1 fun π root => total.2.1 π (.root root))
  simp only [Lemma.Machine.answerWork,Nat.add_mul] at cap
  unfold evalCellBound
  omega

/-- Record the actual call that produced the memo and the host state
    at which another operation can resume. -/
def EvaluatedAt (host : storage.Storage M) (m : Machine) (live : M → List Event → Prop)
    (state : M) (prior : List Event) (ctx : context.Ctx) (h : heap.Heap) (c : Ctx)
    (memo : outcome.Memo) (roots : alloc.vec.Vec outcome.Place) (out : heap.Heap) : Prop :=
  (∃ start final visits, stacks.PlaceStack.new = ok start ∧
    eval.evaluate_roots (stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host)
      ctx h ⟨start,state⟩ = ok (.Ok (memo,roots),out,final) ∧
    StackHistory host (m.after prior) state false final.host final.stack visits ∧
    live final.host (prior ++ visits) ∧ Passed m (prior ++ visits)) ∧
  out.cells.val.length ≤ evalCellBound c h.cells.val.length ∧
  HeapExtends h out ∧ ∃ entries ps,
    (∃ D, c.prog.definitions[c.prog.root]? = some D ∧
      ps = memberPlaces (.mk c.prog.root [] []) D.members) ∧
    AnswerEnv ctx out c memo entries ∧ EvalLaw c entries ∧
    List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val out) roots.val ps ∧
    ∀ π, c.RootPlace π ↔ π ∈ ps

theorem StrictVectors.reserved_bounded (v : StrictVectors host m live a) (tables : TableVectors v.strict t)
    (passes : ∀ {state xs}, live state xs → Passed m xs) (layout : ForwardLayout v.strict)
    (indices : IndexLive m live) (stack : QueryVector stacks.Pending host m live pending)
    (native : PendingLayout host)
    (entries : QueryVector outcome.Entry host m live dense) (size : dense.val ≤ 32)
    (here : live state prior)
    (rep : CtxRep ctx h c) (wf : WfCtx ctx h) (small : CellsSmall h)
    (fits : c.Fits) (precision : c.δ = δRust) (setup : Setup c c.ann) (law : EvalLaw c es)
    (steps : StepLayout m.bits es (workFromCells c es h.cells.val.length))
    (work : 64 * workFromCells c es h.cells.val.length < 2 ^ m.bits) :
    eval.evaluate_reserved host ctx h state ⦃ r => match r.1 with
      | .Err reason => TotalRefused m prior reason
      | .Ok (memo,roots) => EvaluatedAt host m live state prior ctx h c memo roots r.2 ⦄ := by
  have paid := passes here
  have valid : ∀ {st xs}, visitLive live prior st xs → Passed (m.after prior) xs :=
    fun active => paid.after_iff.mpr (passes active)
  have supply := (v.after prior).evalSupply (tracing := false) (tables.after prior) valid
    (layout.after prior) (indices.after prior) (stack.after prior) (entries.after prior) size state
  let model := checkedWorkLive host (m.after prior) state supply v.width
  obtain ⟨start,fresh,_⟩ := spec_imp_exists stack_new
  obtain ⟨⟨decision,out,final⟩,call,result⟩ := spec_imp_exists (evaluate_roots_sized stepRefines
    stepCursor_proof determinism rep wf small fits precision setup law model ⟨start,state⟩ fresh
    ⟨[],.start fresh,by simpa [visitLive] using here⟩)
  unfold eval.evaluate_reserved
  simp only [fresh,bind_ok,call,uncurry,spec_ok]
  cases decision with
  | Err reason =>
    have room : VisitRoom host (m.after prior) state c es (workFromCells c es h.cells.val.length) false :=
      ⟨Nat.le_add_right _ _,work,steps,fun _ obs => native _ _ _ _ obs.layout⟩
    have failed : VisitStop host (m.after prior) state es (workFromCells c es h.cells.val.length) reason false := by
      rcases result with (failure | start) | stop
      · exact .inr (.inl failure)
      · exact .inr (.inl (.inr (.inl (MemoStop.mono (rootMembers_le_entries setup law) start))))
      · exact .inl stop
    obtain ⟨reason,before,n,deny⟩ := failed.refused v.width room
    exact ⟨reason,_,n,List.prefix_append prior before,deny⟩
  | Ok pair =>
    obtain ⟨memo,roots⟩ := pair
    obtain ⟨answer,ps,used,⟨events,hist,active⟩,ext,places,order,all,env,good⟩ := result
    exact ⟨⟨start,final,events,fresh,call,hist,active,passes active⟩,
      used.trans (eval_cells_bound setup law _),ext,
      answer,ps,order,env,good,places,all⟩

/-- The caller needs only vector observations and the test for the
    program, request and initial physical heap. No memo, exact root
    capacity or separate step-by-step space hypotheses are needed. -/
theorem StrictVectors.eval_bounded (v : StrictVectors host m live a) (tables : TableVectors v.strict t)
    (passes : ∀ {state xs}, live state xs → Passed m xs) (layout : ForwardLayout v.strict)
    (indices : IndexLive m live) (stack : QueryVector stacks.Pending host m live pending)
    (native : PendingLayout host)
    (entries : QueryVector outcome.Entry host m live dense) (size : dense.val ≤ 32)
    (here : live state prior)
    (rep : CtxRep ctx h c) (wf : WfCtx ctx h) (paths : RequestPaths h)
    (fits : c.Fits) (precision : c.δ = δRust) (setup : Setup c c.ann)
    (bytes : programStepBytes c.prog (initialBound c h.cells.val.length) < 2 ^ (m.bits - 1)) :
    eval.try_intake host ctx h state ⦃ r => match r.1 with
      | .Err reason => IntakeStop v.intake state prior r.2 reason ∧ TotalRefused m prior reason
      | .Ok accepted => accepted = true ∧ ∃ writes,
        IntakeHistory v.intake state prior r.2 (prior ++ writes) ∧
        PathWrites h.cells.val.length writes ∧ Addressable m.bits writes ∧
        eval.try_eval_with_roots host ctx h r.2 ⦃ u => match u.1 with
          | .Err reason => TotalRefused m (prior ++ writes) reason
          | .Ok (memo,roots) => ∃ (slots : RootBuffers), ∃ n next,
            slots.At host m live r.2 (prior ++ writes) h (rootMembers c) ∧
            ctx.root_count = ok n ∧ n.val = rootMembers c ∧
            h.try_root_space host n r.2 = ok (.Ok (),h,next) ∧
            let history := prior ++ writes ++ slots.events h (rootMembers c)
            live next history ∧ Passed m history ∧
            EvaluatedAt host m live next history ctx h c memo roots u.2 ⦄ ⦄ := by
  obtain ⟨es,law⟩ := setup.structural.evaluate
  obtain ⟨cache,room,steps,work⟩ := evaluation_room setup law bytes
  refine spec_mono (intake_bounded v.intake v.strict.pathSizes here (passes here)
    rep wf setup.planned cache) ?_
  rintro ⟨decision,s⟩ result
  cases decision with
  | Err => exact result
  | Ok accepted =>
    obtain ⟨valid,writes,hist,tracked,layoutFits⟩ := result
    refine ⟨valid.mpr setup.intake,writes,hist,tracked,layoutFits,?_⟩
    obtain ⟨active,paid⟩ := hist.current
    obtain ⟨slots,backing⟩ := v.root_buffers paths active (rootMembers c)
    obtain ⟨n,get,eq,_,reserve⟩ := paths.reserve_roots rep setup v.width active paid
      (by omega) (by omega) backing
    obtain ⟨⟨answer,out,next⟩,call,same,post⟩ := spec_imp_exists reserve
    change out = h at same
    subst out
    unfold eval.try_eval_with_roots
    simp only [get,call,bind_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch]
    cases answer with
    | Err reason =>
      simp only [WorldId.from_err,bind_ok,spec_ok]
      exact TotalRefused.growth post paid (root_heap_layout_for (c := c) room slots.cellSize
        slots.chunkSize slots.wordSize _ _ _ _ (Nat.zero_lt_of_lt paths.valid.inv.index.1)
        backing.backed)
    | Ok token =>
      simp only [bind_ok]
      cases token
      obtain ⟨alive,grants,_⟩ := post
      refine spec_mono (v.reserved_bounded tables passes layout indices stack native entries size
        alive rep wf paths.small fits precision setup law steps work) ?_
      rintro ⟨res,endHeap⟩ seen
      cases res with
      | Err => exact TotalRefused.earlier seen (List.prefix_append _ _)
      | Ok pair =>
        obtain ⟨memo,roots⟩ := pair
        exact ⟨slots,n,next,backing,rfl,eq,call,alive,grants,seen⟩

end Lemma.Ir.Execution
