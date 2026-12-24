module
public import Proofs.Machine.ExplainFinish
public import Proofs.Machine.VisitRoom
public import Proofs.Memo.Denial

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Ir.Execution

open plan.premises

variable {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine} {initial : M}
    {ctx : eval.context.Ctx} {c : Ctx} {memo : eval.outcome.Memo}
    {es : List Entry} {heap : eval.heap.Heap} {π : Place} {W : Nat}
    {named : NamedModel} {root : eval.outcome.Place}

structure ExplanationHost (host : eval.storage.Storage M) (m : Execution.Machine) (initial : M)
    (live : M → List Event → Prop) (word entry : Usize) where
  visit : ResumableVisit host m initial live
  indices : FreshHost Usize host m live word
  entries : FreshHost eval.outcome.Explained host m live entry
  wordSize : word.val ≤ 8
  entrySize : entry.val ≤ 56

/-- Evaluators with a continuation for every historical witness are
    still admissible. New callers only supply the realized continuation. -/
theorem ExplanationHost.ofVisit {live : M → List Event → Prop} {word entry : Usize}
    (physical : VisitHost host m initial)
    (reached : ∀ {state s events}, StackHistory host m initial true state s events → live state events)
    (indices : FreshHost Usize host m live word)
    (entries : FreshHost eval.outcome.Explained host m live entry)
    (wordSize : word.val ≤ 8) (entrySize : entry.val ≤ 56) :
    ExplanationHost host m initial live word entry :=
  ⟨physical.resumable reached,indices,entries,wordSize,entrySize⟩

/-- A stop during output records the trace that requested the allocation,
the actual continuation from the traversal and the first failed event. -/
def FinishStop (host : eval.storage.Storage M) (m : Execution.Machine) (initial : M)
    (memo : eval.outcome.Memo) (bound word entry : Nat) (reason : eval.storage.Stop) : Prop :=
  ∃ (trace : eval.machine.Trace), ∃ state stack events next,
    StackHistory host m initial true state stack events ∧ trace.indices.val.length ≤ bound ∧
    trace.finish (TableBuffer.Blanket Usize host) (TableBuffer.Blanket eval.outcome.Explained host)
      memo state = ok (.Err reason,next) ∧
    PlanRoom.GrowthStop m (events ++ explanationOutput trace.indices.val.length word entry) reason

def ExplanationOk (host : eval.storage.Storage M) (m : Execution.Machine) (initial : M)
    (live : M → List Event → Prop) (word entry : Nat) (ctx : eval.context.Ctx)
    (c : Ctx) (memo : eval.outcome.Memo) (es : List Entry) (π : Place)
    (replay : eval.heap.Heap) (xs : alloc.vec.Vec eval.outcome.Explained) : Prop :=
  CellsSmall replay ∧ xs.val.length ≤ es.length ∧
  (∃ entries, List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val replay) xs.val entries ∧
    ExplainLaw c π entries ∧ entries.Sublist es) ∧
  ∃ trace state stack events next,
    TraceValid ctx c es π replay trace ∧ StackHistory host m initial true state stack events ∧
    trace.finish (TableBuffer.Blanket Usize host) (TableBuffer.Blanket eval.outcome.Explained host)
      memo state = ok (.Ok xs,next) ∧
    let history := events ++ explanationOutput xs.val.length word entry
    live next history ∧ Passed m history

def CheckedExplanation (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (memo : eval.outcome.Memo) (es : List Entry)
    (root : eval.outcome.Place) (π : Place) (W : Nat) : Prop :=
  ∀ {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine} {initial : M}
    {live : M → List Event → Prop} {word entry : Usize},
    ExplanationHost host m initial live word entry → m.bits = Usize.numBits →
    ∃ r replay, eval.try_explain host ctx heap memo root initial = ok (r,replay) ∧
      HeapExtends heap replay ∧ WfHeap ctx.program.exprs.nodes.val replay ∧
      match r with
      | .Err reason => VisitStop host m initial es W reason ∨
          FinishStop host m initial memo es.length word.val entry.val reason
      | .Ok xs => ExplanationOk host m initial live word.val entry.val ctx c memo es π replay xs

theorem checked_explanation (F : WalkFix named ctx c memo es heap W)
    (hroot : PlaceRep ctx.program.exprs.nodes.val heap root π) (hπ : HasEntry es π) :
    CheckedExplanation ctx heap c memo es root π W := by
  intro M host m initial live word entry physical width
  obtain ⟨stack,fresh,_⟩ := spec_imp_exists stack_new
  obtain ⟨active,running,supply,start,back⟩ := physical.visit
  let model := checkedVisitLive supply width es W
  obtain ⟨⟨out,h,final⟩,run,ext,wf,result⟩ := spec_imp_exists
    (trace_spec named F model ⟨stack, initial⟩ ⟨[], supply.active.mpr ⟨StackHistory.start fresh,start⟩⟩
      fresh root hroot hπ)
  dsimp only at result
  unfold eval.try_explain
  rw [fresh, bind_ok, run, bind_ok]
  cases out with
  | Err reason =>
    refine ⟨.Err reason,h,?_,ext,wf,Or.inl result⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  | Ok tr =>
    obtain ⟨⟨events,ready⟩,small,valid⟩ := result
    have hist := (supply.active.mp ready).1
    obtain ⟨xs,answer,length,rep,law,sub,finish⟩ := valid.finish F ext
    obtain ⟨next,⟨okCall,alive⟩ | ⟨reason,denied,failure⟩⟩ := finish
      (CopyTrace.checked_fresh physical.indices width)
      (CopyTrace.checked_fresh physical.entries width) ⟨back ready,hist.passed⟩
    · refine ⟨.Ok xs,h,?_,ext,wf,small,length.le.trans valid.bound,⟨answer,rep,law,sub⟩,
        tr,_,_,events,next,valid,hist,okCall,?_⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,okCall]
      · rw [length]
        exact alive
    · refine ⟨.Err reason,h,?_,ext,wf,Or.inr ⟨tr,_,_,events,next,hist,valid.bound,denied,?_⟩⟩
      · simp [core.result.Result.Insts.CoreOpsTry.branch,denied]
      · obtain ⟨bytes,⟨rfl,fail⟩ | ⟨rfl,fail⟩⟩ := failure
        · exact ⟨bytes,fail⟩
        · exact ⟨bytes,fail⟩

/-- An explanation with room returns when the host grants the requests that the explanation
makes: those of its visit (`RunGranted`) and the output of its trace, at the history at which the
visit ends. -/
theorem CheckedExplanation.granted_requests
    (checked : CheckedExplanation ctx heap c memo es root π W)
    {live : M → List Event → Prop} {word entry : Usize}
    (physical : ExplanationHost host m initial live word entry) (width : m.bits = Usize.numBits)
    (room : VisitRoom host m initial c es W)
    (visit : RunGranted host m initial es es.length es.length W)
    (output : ∀ {trace : eval.machine.Trace} {state stack events next result},
      StackHistory host m initial true state stack events →
      trace.indices.val.length ≤ es.length →
      trace.finish (TableBuffer.Blanket Usize host) (TableBuffer.Blanket eval.outcome.Explained host)
        memo state = ok (result,next) →
      Execution.Granted (m.after events)
        (explanationOutput trace.indices.val.length word.val entry.val)) :
    ∃ xs replay, eval.try_explain host ctx heap memo root initial = ok (.Ok xs,replay) ∧
      HeapExtends heap replay ∧ WfHeap ctx.program.exprs.nodes.val replay ∧
      ExplanationOk host m initial live word.val entry.val ctx c memo es π replay xs := by
  obtain ⟨r,replay,call,ext,wf,result⟩ := checked physical width
  cases r with
  | Ok xs => exact ⟨xs,replay,call,ext,wf,result⟩
  | Err reason =>
    rcases result with stop | stop
    · exact (stop.granted width room visit).elim
    obtain ⟨_,_,_,_,_,hist,count,finish,failure⟩ := stop
    have work := (Nat.mul_le_mul_left 64 room.bound).trans_lt room.fits
    obtain ⟨_,before,bytes,after,split,denied⟩ := failure.denied hist.passed
      (explanationOutput_layout m.positive work count physical.wordSize physical.entrySize)
    exact absurd ((output hist count finish before bytes after split).symm.trans denied)
      (by decide)

theorem CheckedExplanation.granted
    (checked : CheckedExplanation ctx heap c memo es root π W)
    {live : M → List Event → Prop} {word entry : Usize}
    (physical : ExplanationHost host m initial live word entry) (width : m.bits = Usize.numBits)
    (room : VisitRoom host m initial c es W)
    (grants : ∀ before bytes, m.grants before bytes = true) :
    ∃ xs replay, eval.try_explain host ctx heap memo root initial = ok (.Ok xs,replay) ∧
      HeapExtends heap replay ∧ WfHeap ctx.program.exprs.nodes.val replay ∧
      ExplanationOk host m initial live word.val entry.val ctx c memo es π replay xs :=
  checked.granted_requests physical width room (RunGranted.of_all grants)
    (fun _ _ _ => granted_of_all grants _ _)

end Lemma.Machine
