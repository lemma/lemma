module
public import Proofs.Machine.ExplainChecked
public import Proofs.Unbounded.ExplainWalk

/-! The two calls of the explanation, `explain` and `try_explain`, when they stop: the stop for
the indices is said of what the call holds (`ExplainHeld`), and every other stop is a request for
storage of the call (`ExplainStorageStop`). Both follow `Lemma.Machine.explain_place_spec` and
`Lemma.Machine.checked_explanation`, with `trace_held` in the place of `trace_spec`. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Unbounded

open Lemma.Link Lemma.Ir Lemma.Machine

variable {ctx : eval.context.Ctx} {c : Ctx} {memo : eval.outcome.Memo}
    {es : List Entry} {heap : eval.heap.Heap} {π : Place} {W : Nat}
    {named : NamedModel} {root : eval.outcome.Place}

/-- A vector that the direct walk keeps for each entry gains its element. It does not stop. -/
theorem keep_direct_held {T : Type} {blocked : eval.storage.Stop → Prop} :
    Keeps boundedWork (eval.stacks.PlaceStack.Insts.Lemma_irPlanTypingSlot T) es.length
      blocked := by
  intro s row value active lt room
  obtain ⟨out,call,eq⟩ := spec_imp_exists (alloc.vec.Vec.push_spec row value room)
  simp [eval.stacks.PlaceStack.Insts.Lemma_irPlanTypingSlot.store,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store, call, eq, boundedWork]

/-- A vector that the checked walk keeps for each entry gains its element, or the request for its
storage stops the call (`RetainStop`). -/
theorem keep_checked_held {T M : Type} {host : eval.storage.Storage M} {m : Execution.Machine}
    {initial : M} {live : M → List Execution.Event → Prop}
    {running : M → eval.stacks.PlaceStack → List Execution.Event → Prop}
    (physical : Execution.VisitSupply host m initial live running)
    (width : m.bits = Usize.numBits) (item : Execution.TraceItem T)
    {blocked : eval.storage.Stop → Prop}
    (retained : ∀ {reason}, Execution.RetainStop host m initial es.length reason →
      blocked reason) :
    Keeps (checkedWorkLive host m initial physical.toEvalSupply width)
      (eval.stacks.CheckedStack.Insts.Lemma_irPlanTypingSlot T host) es.length blocked := by
  rintro ⟨s,state⟩ row x ⟨events,hist⟩ lt room
  obtain ⟨r,next,out,call,post⟩ := physical.save hist width item row x lt
  cases r with
  | Err reason =>
    simp [eval.stacks.CheckedStack.Insts.Lemma_irPlanTypingSlot.store,
      plan.typing.Slot.Blanket.store,
      call,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact retained post
  | Ok k =>
    obtain ⟨value,later,live⟩ := post
    simp only [eval.stacks.CheckedStack.Insts.Lemma_irPlanTypingSlot.store,
      plan.typing.Slot.Blanket.store, call, uncurry, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, spec_ok]
    exact ⟨⟨later,live⟩,rfl,value⟩

/-- A stop of the direct `explain` is for the indices, and `ExplainHeld` says what the memo of
the call and the heap that the call returns hold at the check. -/
theorem explain_place_held (F : WalkFix named ctx c memo es heap W)
    (hroot : PlaceRep ctx.program.exprs.nodes.val heap root π) (hπ : HasEntry es π)
    {s : eval.storage.Stop} {replay : eval.heap.Heap}
    (call : eval.explain ctx heap memo root = ok (.Err s, replay)) :
    s = .Index ∧ ExplainHeld c es replay := by
  obtain ⟨stack,fresh,_⟩ := spec_imp_exists stack_new
  obtain ⟨⟨out,h,final⟩,run,ext,wf,result⟩ := spec_imp_exists
    (trace_held named F boundedWork (boundedWork.failed es W) False.elim (fun failed => failed)
      keep_direct_held keep_direct_held stack trivial fresh root hroot hπ)
  unfold eval.explain at call
  rw [fresh, bind_ok] at call
  dsimp only at result
  cases out with
  | Err stop =>
    simp [run, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at call
    obtain ⟨rfl, rfl⟩ := call
    rcases result with held | ⟨kind, large⟩
    · exact held
    · exact ⟨kind, ExplainHeld.entries large⟩
  | Ok tr =>
    obtain ⟨_,small,valid⟩ := result
    obtain ⟨xs,answer,count,rep,law,sub,finish⟩ := valid.finish F ext
    have direct := finish (state := ()) (prior := [])
      (CopyTrace.direct_fresh _ 8) (CopyTrace.direct_fresh _ 56)
      trivial
    simp [run, core.result.Result.Insts.CoreOpsTry.branch,
      CopyTrace.direct_ok direct, uncurry] at call

/-- A stop of the checked `try_explain` is for the indices at a check of room, with what the memo
of the call and the returned heap hold at the check (`ExplainHeld`), or it is a request for
storage of the call (`ExplainStorageStop`). -/
theorem checked_explanation_held (F : WalkFix named ctx c memo es heap W)
    (hroot : PlaceRep ctx.program.exprs.nodes.val heap root π) (hπ : HasEntry es π)
    {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine} {initial : M}
    {live : M → List Execution.Event → Prop} {word entry : Usize}
    (physical : ExplanationHost host m initial live word entry) (width : m.bits = Usize.numBits)
    {reason : eval.storage.Stop} {replay : eval.heap.Heap}
    (call : eval.try_explain host ctx heap memo root initial = ok (.Err reason, replay)) :
    (reason = .Index ∧ ExplainHeld c es replay) ∨
      ExplainStorageStop host m initial memo es W word.val entry.val reason := by
  obtain ⟨stack,fresh,_⟩ := spec_imp_exists stack_new
  obtain ⟨active,running,supply,start,back⟩ := physical.visit
  obtain ⟨⟨out,h,final⟩,run,ext,wf,result⟩ := spec_imp_exists
    (trace_held named F (checkedWorkLive host m initial supply.toEvalSupply width)
      (fun stop =>
        (Execution.StackStop host m initial es.length stop true ∨
          Execution.MemoStop host m initial es.length stop true ∨
          Execution.StepStop host m initial es W stop true) ∨
        Execution.RetainStop host m initial es.length stop)
      (fun begun => Or.inl (Or.inr (Or.inl begun)))
      (fun failed => Or.inl failed)
      (keep_checked_held supply width .index (fun kept => Or.inr kept))
      (keep_checked_held supply width .reads (fun kept => Or.inr kept))
      ⟨stack, initial⟩
      ⟨[], supply.active.mpr ⟨Execution.StackHistory.start fresh,start⟩⟩
      fresh root hroot hπ)
  dsimp only at result
  unfold eval.try_explain at call
  rw [fresh, bind_ok, run, bind_ok] at call
  cases out with
  | Err stop =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] at call
    obtain ⟨rfl, rfl⟩ := call
    rcases result with held | growth | retained
    · exact Or.inl held
    · exact Or.inr (Or.inl growth)
    · exact Or.inr (Or.inr (Or.inl retained))
  | Ok tr =>
    obtain ⟨⟨events,ready⟩,small,valid⟩ := result
    have hist := (supply.active.mp ready).1
    obtain ⟨xs,answer,length,rep,law,sub,finish⟩ := valid.finish F ext
    obtain ⟨next,⟨okCall,alive⟩ | ⟨stop,denied,failure⟩⟩ := finish
      (CopyTrace.checked_fresh physical.indices width)
      (CopyTrace.checked_fresh physical.entries width) ⟨back ready,hist.passed⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch, okCall] at call
    · simp [core.result.Result.Insts.CoreOpsTry.branch, denied] at call
      obtain ⟨rfl, rfl⟩ := call
      refine Or.inr (Or.inr (Or.inr ⟨tr,_,_,events,next,hist,valid.bound,denied,?_⟩))
      obtain ⟨bytes,⟨rfl,fail⟩ | ⟨rfl,fail⟩⟩ := failure
      · exact ⟨bytes,fail⟩
      · exact ⟨bytes,fail⟩

end Lemma.Unbounded
