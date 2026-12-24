module
public import Proofs.Machine.TotalResponse
public import Proofs.Unbounded.TotalModel
public import Proofs.Unbounded.TotalRunFound
import Proofs.PlacedLaw

/-! The cause of a stop of the checked `total` (`eval.try_total`, `eval.total_with_host`), which
`tryTotal_ends` (`Proofs/Unbounded/Total.lean`) leaves open for a stop that is not a refusal.

`Lemma.Machine.total_with_host_spec` ends a stop in
`Stopped W reason ∨ ExplainFailure m prior reason`. The first clause names the work of an answer and
not what the run holds. The second holds of every machine and every history for a stop for the
indices and for a layout stop (`totalClause_index`, `totalClause_layout`). The cause is known one
level below and is dropped in `Lemma.Machine.TotalStop.from_prefix` and
`Lemma.Machine.VisitStop.from_prefix`. The statements of this file keep it:

* `TryTotalStop`: the stage of the call that stops, with what the lemma of that stage states. The
  check of the cells of the heap of the call, the root instance, the root places, the memo, or the
  run for every place of the request (`TotalStopFound`).
* `TotalStopFound`: `Lemma.Machine.TotalStop` with the stop of a check said of what the run holds
  (`FoundTotal`) where the other says `Stopped W`. A stop of a write keeps the history of the run,
  the shape of the write and the request that fails. A stop of a visit keeps the history and the
  stop of the storage of the visit (`VisitStorageStop`), which has no clause for a figure of work.
* `total_with_host_found`, `try_total_found`, `tryTotal_cause`: the calls, with these stops.

No statement of this file has a premise on the work of an answer, on room (`TotalRoom`), on a
layout (`StepLayout`) or on addressable events. The work `W` stays where the existing definitions
name it (`TotalHistory`, `TotalWrites`, `StepStop`): there it bounds a count from above and is no
premise. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Unbounded

open Lemma.Link Lemma.Link.PlanRoom Lemma.Ir Lemma.Ir.Execution Lemma.Machine

section Stops

variable {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine}

/-- The stops of the storage of a visit, as `Lemma.Machine.VisitStop` has them, without the clause
for a figure of work: a push on the stack of the places whose rule waits, a write of the memo, a
write of a rule, or the append of a position or of the places read to the trail. Each names the
history of the visit and the request that fails. -/
def VisitStorageStop (host : eval.storage.Storage M) (m : Execution.Machine) (initial : M)
    (es : List Entry) (W : Nat) (reason : eval.storage.Stop) : Prop :=
  (StackStop host m initial es.length reason true ∨
      MemoStop host m initial es.length reason true ∨
      StepStop host m initial es W reason true) ∨
    RetainStop host m initial es.length reason

theorem VisitStorageStop.visitStop {initial : M} {es : List Entry} {W : Nat}
    {reason : eval.storage.Stop} (stop : VisitStorageStop host m initial es W reason) :
    VisitStop host m initial es W reason := by
  rcases stop with storage | save
  · exact Or.inr (Or.inl storage)
  · exact Or.inr (Or.inr ⟨rfl, save⟩)

/-- What stops a visit of the checked `total` in the heap `heap`: a check of a length that the run
of the place holds (`Found`), or the storage of the visit (`VisitStorageStop`). -/
def VisitStopFound (host : eval.storage.Storage M) (m : Execution.Machine) (initial : M)
    (c : Ctx) (es : List Entry) (heap : eval.heap.Heap) (W : Nat)
    (reason : eval.storage.Stop) : Prop :=
  Found c es heap reason ∨ VisitStorageStop host m initial es W reason

/-- `Lemma.Machine.keep_checked_live` with the stop of `VisitStopFound`: the append to the trail
stops only for its own request. -/
theorem keep_checked_found {T : Type} {initial : M} {c : Ctx} {es : List Entry}
    {heap : eval.heap.Heap} {W : Nat} {live : M → List Event → Prop}
    {running : M → eval.stacks.PlaceStack → List Event → Prop}
    (physical : VisitSupply host m initial live running) (width : m.bits = Usize.numBits)
    (item : TraceItem T) :
    Lemma.Machine.Keeps (checkedWorkLive host m initial physical.toEvalSupply width)
      (eval.stacks.CheckedStack.Insts.Lemma_irPlanTypingSlot T host) es.length
      (VisitStopFound host m initial c es heap W) := by
  rintro ⟨s,state⟩ row x ⟨events,hist⟩ lt room
  obtain ⟨r,next,out,call,post⟩ := physical.save hist width item row x lt
  cases r with
  | Err reason =>
    simp [eval.stacks.CheckedStack.Insts.Lemma_irPlanTypingSlot.store,
      plan.typing.Slot.Blanket.store,
      call,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact Or.inr (Or.inr post)
  | Ok k =>
    obtain ⟨value,later,alive⟩ := post
    simp only [eval.stacks.CheckedStack.Insts.Lemma_irPlanTypingSlot.store,
      plan.typing.Slot.Blanket.store, call, uncurry, bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, spec_ok]
    exact ⟨⟨later,alive⟩,rfl,value⟩

/-- A visit of the checked `total`, as `Lemma.Machine.checked_total_visit_live` has it, with the
stop of `VisitStopFound`: a check of a length that the run of the place holds, or a request of the
storage of the visit that the machine does not meet. -/
theorem checked_total_visit_found {initial : M} {prior : List Event} (passed : Passed m prior)
    {live : M → List Event → Prop}
    {running : M → eval.stacks.PlaceStack → List Event → Prop}
    (physical : VisitSupply host (m.after prior) initial live running)
    (here : live initial []) (width : m.bits = Usize.numBits)
    (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
    {E es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {root : eval.outcome.Place} (hdet : Determinism c) (hE : IsAnswer c E)
    (hEall : ∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i)
    (hDB : ∀ e ∈ E, e.outcome.DimBounded) (hNum : NumsFit E)
    (hHas : ∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u)
    {rates : RunRates} (valid : rates.Valid c E) {W : Nat} (hW : WorkFor c E W)
    (trail : eval.machine.Trail) (hkey : trail.key.val = c.prog.maxKey)
    (hbud : heap.cells.val.length + c.requestPaths + rates.entry * (E.length - es0.length) +
      rates.push * E.length + (rates.supplied - supSum c es0) ≤ W + named.size trail.named)
    (henv : AnswerEnv ctx heap c memo es0)
    (hsub : ∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place)
    (hroot : PlaceRep ctx.program.exprs.nodes.val heap root π0)
    (hπ0 : ∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π0)
    (hkept : trail.keep = true → KeptRep ctx.program.exprs.nodes.val heap trail.reads es0)
    (hninv : named.Inv ctx c heap (Memo.ofEntries es0) trail.named) :
    eval.machine.TotalHost.Blanket.visit host initial ctx heap memo trail root ⦃ r =>
      match r.1 with
      | .Err reason => VisitStopFound host (m.after prior) initial c E heap W reason
      | .Ok next => RunPost named ctx c E heap es0 π0 trail rates r.2 ∧
          ∃ stack events, running next stack events ∧
            Passed m (prior ++ events) ∧ stack.top.val = 0 ⦄ := by
  unfold eval.machine.TotalHost.Blanket.visit
  obtain ⟨stack,fresh,-,empty,items⟩ := spec_imp_exists stack_new
  rw [fresh,bind_ok]
  have ready : Lemma.Machine.StackOk stack E.length := by
    refine ⟨?_,?_⟩ <;> simp [empty,items]
  refine spec_bind (run_on_stack_found named hdet hE hEall hDB hNum hHas valid hW trail hkey hbud
    henv hsub hroot hπ0 hkept hninv
    (checkedWorkLive host (m.after prior) initial physical.toEvalSupply width)
    (VisitStopFound host (m.after prior) initial c E heap W)
    (fun failed => Or.inr (Or.inl failed)) (fun found => Or.inl found)
    (fun _ => keep_checked_found physical width .reads) ⟨stack, initial⟩
    ⟨[], physical.active.mpr ⟨StackHistory.start fresh,here⟩⟩ ready empty) ?_
  rintro ⟨result,h,table,kept,final⟩ post
  cases result with
  | Err reason =>
    have failed : VisitStopFound host (m.after prior) initial c E heap W reason := post
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact failed
  | Ok =>
    obtain ⟨run,⟨events,hist⟩,_,top⟩ := post
    simp only [uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,spec_ok]
    exact ⟨run,final.stack,events,hist,passed.after_iff.mp (physical.active.mp hist).1.passed,top⟩

/-- What stops the run of the checked `total` for every place of the request, as
`Lemma.Machine.TotalStop` has it, with the stop of a check said of what the run holds. `start` is
the heap in which the run starts.

* `limit`: a check of a length that the run holds (`FoundTotal c E start`), where `TotalStop` has
  `Stopped W`.
* `write`: a write between two visits. `before` is the history of the run so far, which the machine
  met; `xs` are the events of the write, of the shape `TotalWrites`; the first event of
  `before ++ xs` that the machine does not meet is an allocation that it refuses or that a layout
  does not hold.
* `visit`: the storage of a visit after the history `before` (`VisitStorageStop`). -/
inductive TotalStopFound (host : eval.storage.Storage M) (m : Execution.Machine) (initial : M)
    (prior : List Event) (c : Ctx) (E : List Entry) (start : eval.heap.Heap) (W : Nat) :
    eval.storage.Stop → Prop where
  | limit {reason} : FoundTotal c E start reason →
      TotalStopFound host m initial prior c E start W reason
  | write {s before xs reason} : TotalHistory host m initial prior E.length W s before →
      Passed m before → TotalWrites E.length W xs → SC.WriteStop m (before ++ xs) reason →
      TotalStopFound host m initial prior c E start W reason
  | visit {s before reason} : TotalHistory host m initial prior E.length W s before →
      Passed m before → VisitStorageStop host (m.after before) s E W reason →
      TotalStopFound host m initial prior c E start W reason

/-- What stops a run from a later heap stops a run from an earlier heap. -/
theorem TotalStopFound.from {initial : M} {prior : List Event} {c : Ctx} {E : List Entry}
    {start later : eval.heap.Heap} {W : Nat} {reason : eval.storage.Stop}
    (ext : HeapExtends start later)
    (stop : TotalStopFound host m initial prior c E later W reason) :
    TotalStopFound host m initial prior c E start W reason := by
  cases stop with
  | limit found => exact TotalStopFound.limit (FoundTotal.from ext found)
  | write trace paid shape denied => exact TotalStopFound.write trace paid shape denied
  | visit trace paid failed => exact TotalStopFound.visit trace paid failed

/-- **A stop of the run for the indices.** It is a check of a length that the run holds
(`FoundTotal`), or a push of a visit, on the stack of the places whose rule waits or on the trail,
whose index the machine word does not hold (`StackStop` and `RetainStop` name the vector and
`stopAt` of one more than its length). A write between two visits does not stop for the indices. -/
theorem TotalStopFound.index {initial : M} {prior : List Event} {c : Ctx} {E : List Entry}
    {start : eval.heap.Heap} {W : Nat}
    (stop : TotalStopFound host m initial prior c E start W .Index) :
    FoundTotal c E start .Index ∨
      ∃ s before, TotalHistory host m initial prior E.length W s before ∧ Passed m before ∧
        (StackStop host (m.after before) s E.length .Index true ∨
          RetainStop host (m.after before) s E.length .Index) := by
  cases stop with
  | limit found => exact Or.inl found
  | write trace paid shape denied =>
    obtain ⟨bytes, ⟨eq, _⟩ | ⟨eq, _⟩⟩ := denied
    · cases eq
    · cases eq
  | visit trace paid failed =>
    rcases failed with (stack | memo | step) | save
    · exact Or.inr ⟨_, _, trace, paid, Or.inl stack⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, fail⟩ := memo
      exact False.elim fail
    · obtain ⟨_, _, _, _, _, _, _, _, _, fail⟩ := step
      exact False.elim fail
    · exact Or.inr ⟨_, _, trace, paid, Or.inr save⟩

/-- **A layout stop of the run.** It is a write between two visits: among the events `xs` of the
write is an allocation of `bytes`, after events that the machine all met, and `bytes` is at least
half of the address space. Or it is the storage of a visit (`VisitStorageStop`). No check of a
length gives a layout stop. -/
theorem TotalStopFound.layout {initial : M} {prior : List Event} {c : Ctx} {E : List Entry}
    {start : eval.heap.Heap} {W : Nat}
    (stop : TotalStopFound host m initial prior c E start W .Layout) :
    (∃ s before xs, TotalHistory host m initial prior E.length W s before ∧
        TotalWrites E.length W xs ∧ ∃ pre bytes post,
          xs = pre ++ Event.allocate bytes :: post ∧ Passed m (before ++ pre) ∧
          2 ^ (m.bits - 1) ≤ bytes) ∨
      ∃ s before, TotalHistory host m initial prior E.length W s before ∧ Passed m before ∧
        VisitStorageStop host (m.after before) s E W .Layout := by
  cases stop with
  | limit found => exact absurd found.index (by intro eq; cases eq)
  | write trace paid shape denied =>
    obtain ⟨bytes, ⟨eq, _⟩ | ⟨_, failed⟩⟩ := denied
    · cases eq
    · obtain ⟨pre, post, eq, passed, large⟩ := layout_names (paid.failure_after.mpr failed)
      exact Or.inl ⟨_, _, _, trace, shape, pre, bytes, post, eq, paid.after_iff.mp passed, large⟩
  | visit trace paid failed => exact Or.inr ⟨_, _, trace, paid, failed⟩

/-- The checked host of the run of `total`, as `Lemma.Machine.TotalStorage.model` has it, with the
stop of `TotalStopFound`. `origin` is the heap in which the run starts. A check of a visit is of a
heap that extends `origin`, so it is a check of the run. -/
def checkedTotalFound {live : M → List Event → Prop} {word entry place : Usize}
    (b : TotalStorage host m live word entry place)
    (width : m.bits = Usize.numBits) (initial : M) (prior : List Event) (c : Ctx)
    (E : List Entry) (origin : eval.heap.Heap) (W : Nat) :
    QueueModelFound (eval.machine.TotalHost.Blanket host) c E origin W where
  live := TotalLive host m live initial prior E W
  blocked := TotalStopFound host m initial prior c E origin W
  limit := TotalStopFound.limit
  rules := by
    rintro state ⟨before,trace,here,paid⟩ n small bound
    refine ⟨b.writer width before n small,rfl,rfl,⟨[],.empty,by simpa using here,by simpa using paid⟩,?_,?_⟩
    · rintro next ⟨xs,cost,alive,pass⟩
      exact ⟨_,.write trace (.rules bound cost),alive,pass⟩
    · rintro reason ⟨xs,cost,stop⟩
      exact .write trace paid (.rules bound cost) stop
  bodies := by
    rintro state ⟨before,trace,here,paid⟩ cells places small cellBound placeBound
    refine ⟨b.bodies b.strict width before cells places small,
      ⟨rfl,rfl,⟨[],.empty,by simpa using here,by simpa using paid⟩,?_,?_⟩,rfl⟩
    · rintro next ⟨xs,cost,alive,pass⟩
      exact ⟨_,.write trace (.bodies cellBound placeBound cost),alive,pass⟩
    · rintro reason ⟨xs,cost,stop⟩
      exact .write trace paid (.bodies cellBound placeBound cost) stop
  values := by
    rintro state ⟨before,trace,here,paid⟩
    refine ⟨b.reader b.strict width before W,
      ⟨rfl,rfl,⟨[],.empty,by simpa using here,by simpa using paid⟩,?_,?_⟩,rfl,rfl⟩
    · rintro next ⟨xs,cost,alive,pass⟩
      exact ⟨_,.write trace (.scan cost),alive,pass⟩
    · rintro reason ⟨xs,cost,stop⟩
      exact .write trace paid (.scan cost) stop
  visit := by
    rintro state ⟨before,trace,here,paid⟩ named ctx es π heap memo root hd he all db num has
      rates valid work trail key budget env sub rep member kept inv ext
    obtain ⟨active,running,supply,start,back⟩ := b.visit here paid
    refine spec_mono (checked_total_visit_found paid supply start width named hd he all db
      num has valid work trail key budget env sub rep member kept inv) ?_
    rintro ⟨result,h,table,keptTrail⟩ post
    cases result with
    | Err reason =>
      have failed : VisitStopFound host (m.after before) state c E heap W reason := post
      rcases failed with found | stop
      · exact TotalStopFound.limit (Or.inl (Found.from ext found))
      · exact TotalStopFound.visit trace paid stop
    | Ok next =>
      obtain ⟨run,stack,xs,hist,pass,top⟩ := post
      exact ⟨⟨_,.visit trace (supply.active.mp hist).1,back hist,pass⟩,run⟩
  start := by
    rintro state empty ⟨before,trace,here,paid⟩ ordinary
    have charge : TotalWrites E.length W (typeStart word.val) := .processed (.start b.wordSize)
    obtain ⟨next,⟨create,pass⟩ | ⟨reason,create,denial⟩⟩ :=
      checked_new_index b.slots here paid width ordinary
    · simp [eval.table.IndexBuffer.Blanket.index,create]
      exact ⟨_,.write trace charge,pass⟩
    · simp [eval.table.IndexBuffer.Blanket.index,create]
      exact .write trace paid charge denial
  mark := by
    rintro state table out key added ⟨before,trace,here,paid⟩ few ordinary
    obtain ⟨xs,cost,next,attempt⟩ := b.mark width here paid (Nat.lt_succ_of_le few) ordinary
    rcases attempt with ⟨put,alive,pass⟩ | ⟨reason,put,failure⟩
    · simp [eval.table.IndexBuffer.Blanket.remember,put]
      exact ⟨_,.write trace (.processed cost),alive,pass⟩
    · simp [eval.table.IndexBuffer.Blanket.remember,put]
      exact .write trace paid (.processed cost) (index_denial failure)
  enqueue := by
    rintro state ⟨before,trace,here,paid⟩ n small
    refine ⟨b.queue width before n,rfl,⟨[],.empty,by simpa using here,by simpa using paid⟩,?_,?_⟩
    · rintro next ⟨xs,cost,alive,pass⟩
      exact ⟨_,.write trace (.pending small cost),alive,pass⟩
    · rintro reason ⟨xs,cost,stop⟩
      exact .write trace paid (.pending small cost) stop

/-- What stops the checked `total` (`eval.total_with_host`), by the stage of the call that stops,
each as the lemma of the stage states it. `heap` is the heap of the call and `prior` the history
before it. `word` is the stride of an index slot and `item` that of an entry of the memo.

* `cells`: the check of the cells of the heap of the call against an eighth of the indices
  (`start_room`).
* `root`: the instance of the root definition; `xs` are the events of its collection
  (`Lemma.Machine.total_instance`).
* `places`: the frames of the root places, after a history that the machine met; `cells` are the
  cells of the heap with the root instance (`Lemma.Machine.total_roots`).
* `memo`: the new memo for `roots` places (`Lemma.Link.MemoSpec.checked_new`).
* `run`: the run for every place of the request from the state `state` and the history `history`
  (`TotalStopFound`). -/
inductive TryTotalStop (host : eval.storage.Storage M) (m : Execution.Machine)
    (word item : Usize) (c : Ctx) (E : List Entry) (heap : eval.heap.Heap) (prior : List Event) :
    eval.storage.Stop → Prop where
  | cells {reason} : reason = eval.storage.Stop.Index → heapRoom < heap.cells.val.length →
      TryTotalStop host m word item c E heap prior reason
  | root {reason xs} : Collection heap.cells.val.length 0 16 xs →
      GrowthStop m (prior ++ xs) reason → TryTotalStop host m word item c E heap prior reason
  | places {reason history cells} : prior <+: history → Passed m history →
      cells ≤ heap.cells.val.length + 1 → CellStop m history (cells + rootMembers c) reason →
      TryTotalStop host m word item c E heap prior reason
  | memo {reason history roots} : prior <+: history → Passed m history →
      roots ≤ rootMembers c →
      GrowthStop m (history ++ memoStart roots item.val word.val) reason →
      TryTotalStop host m word item c E heap prior reason
  | run {reason state history} : prior <+: history → Passed m history →
      TotalStopFound host m state history c E heap (workFromCells c E heap.cells.val.length)
        reason →
      TryTotalStop host m word item c E heap prior reason

/-- **A stop of the checked `total` for the indices.** It is a check of a length that the run holds
(`FoundTotal`, with the cells of the heap of the call), or a push of a visit whose index the
machine word does not hold. The root instance, the root places, the memo and the writes between
two visits do not stop for the indices. -/
theorem TryTotalStop.index {word item : Usize} {c : Ctx} {E : List Entry}
    {heap : eval.heap.Heap} {prior : List Event}
    (stop : TryTotalStop host m word item c E heap prior .Index) :
    FoundTotal c E heap .Index ∨
      ∃ state history s before, prior <+: history ∧
        TotalHistory host m state history E.length (workFromCells c E heap.cells.val.length)
          s before ∧ Passed m before ∧
        (StackStop host (m.after before) s E.length .Index true ∨
          RetainStop host (m.after before) s E.length .Index) := by
  cases stop with
  | cells kind large => exact Or.inl (Or.inl (Found.cells kind large))
  | root shape fail => exact False.elim fail
  | places pre pass few stopped =>
    obtain ⟨_, _, _, _, fail, _⟩ := stopped
    exact False.elim fail
  | memo pre pass few fail => exact False.elim fail
  | run pre pass stopped =>
    rcases stopped.index with found | ⟨s, before, trace, paid, push⟩
    · exact Or.inl found
    · exact Or.inr ⟨_, _, s, before, pre, trace, paid, push⟩

end Stops

section Calls

variable {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine}
    {live : M → List Event → Prop} {word entry place cell item : Usize}
    {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx} {E : List Entry}
    {state : M} {prior : List Event} {roots : alloc.vec.Vec eval.outcome.Place}

/-- The run of the checked `total` for every place of the request, as
`Lemma.Machine.checked_total_run` runs it: what stops it (`TotalStopFound`), said of the heap
`heap` of the call. -/
theorem checked_total_run_stop (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    (access : TotalStorage host m live word entry place) (width : m.bits = Usize.numBits)
    (here : live state prior) (paid : Passed m prior)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hrepr : c.Fits)
    (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : TotalLaw c E)
    {h : eval.heap.Heap} (hext : HeapExtends heap h) (validHeap : WfHeap ctx.program.exprs.nodes.val h)
    (small : CellsSmall h) (cells : h.cells.val.length ≤ heap.cells.val.length + rootMembers c + 1)
    {ps : List Place} (order : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) roots.val ps)
    (count : ps.length ≤ rootMembers c) (cover : ∀ π, c.RootPlace π ↔ π ∈ ps)
    {memo : eval.outcome.Memo} (empty : eval.outcome.Memo.with_capacity roots.len = ok memo) :
    eval.machine.run_total (eval.machine.TotalHost.Blanket host) ctx h memo roots state ⦃ r =>
      match r.1 with
      | .Err reason => TotalStopFound host m state prior c E heap
          (workFromCells c E heap.cells.val.length) reason
      | .Ok _ => True ⦄ := by
  obtain ⟨m0,hm0,entries,index,slots⟩ := spec_imp_exists Lemma.Bytes.memo_new_slots_spec
  rw [MemoSpec.memo_capacity_eq,hm0] at empty
  have same : m0 = memo := by simpa using empty
  subst memo
  have env := start_env hrep hwf hrepr hδ hset hext validHeap small entries index slots
  have all := hE.placedIn
  have db := Lemma.F1.f1_dimBounded_answer hset hE.1 all
  have nums := numsFit_answer hset hE.1 all
  have has := placesInProgram_answer hset hE.1 all
  have valid := ratesOf_valid (hdet c) hE.1
  let W := workFromCells c E heap.cells.val.length
  have work : WorkFor c E W := (machineWork_for c E).mono (Nat.le_add_right ..)
  have bound := machineWork_total c E (cells := c.requestCost + c.requestPaths + rootMembers c + 1)
    (Nat.le_refl _) count
  let model := checkedTotalFound access width state prior c E h W
  have start : model.live state := ⟨prior,.start,here,paid⟩
  refine spec_mono (run_total_found (rustNamed hS hC) (hdet c) hE.1 all hE.cover db nums has valid
    work (instDefined_placed hset) env (roots := roots) order (fun π h => (cover π).mpr h)
    (fun π h => (cover π).mp h) (by unfold W workFromCells; omega) model state start) ?_
  rintro ⟨decision,final,table⟩ post
  cases decision with
  | Err reason =>
    have stop : TotalStopFound host m state prior c E h W reason := post
    exact TotalStopFound.from hext stop
  | Ok next => exact True.intro

/-- The run of the checked `total` for every place of the request, as
`Lemma.Machine.checked_total_run` has it, with the stop of `TotalStopFound`. What it returns is
what `checked_total_run` states. -/
theorem checked_total_run_found (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    (access : TotalStorage host m live word entry place) (width : m.bits = Usize.numBits)
    (here : live state prior) (paid : Passed m prior)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (hrepr : c.Fits)
    (hδ : c.δ = δRust) (hset : Setup c c.ann) (hE : TotalLaw c E)
    {h : eval.heap.Heap} (hext : HeapExtends heap h) (validHeap : WfHeap ctx.program.exprs.nodes.val h)
    (small : CellsSmall h) (cells : h.cells.val.length ≤ heap.cells.val.length + rootMembers c + 1)
    {ps : List Place} (order : List.Forall₂ (PlaceRep ctx.program.exprs.nodes.val h) roots.val ps)
    (count : ps.length ≤ rootMembers c) (cover : ∀ π, c.RootPlace π ↔ π ∈ ps)
    {memo : eval.outcome.Memo} (empty : eval.outcome.Memo.with_capacity roots.len = ok memo) :
    eval.machine.run_total (eval.machine.TotalHost.Blanket host) ctx h memo roots state ⦃ r =>
      match r.1 with
      | .Err reason => TotalStopFound host m state prior c E heap
          (workFromCells c E heap.cells.val.length) reason
      | .Ok next => TotalLive host m live state prior E (workFromCells c E heap.cells.val.length)
          next ∧ TotalResult ctx r.2.1 c r.2.2 heap ⦄ := by
  obtain ⟨⟨decision,final,table⟩,call,known⟩ := spec_imp_exists (checked_total_run hS hC hdet
    access width here paid hrep hwf hrepr hδ hset hE hext validHeap small cells order count cover
    empty)
  obtain ⟨other,again,found⟩ := spec_imp_exists (checked_total_run_stop hS hC hdet
    access width here paid hrep hwf hrepr hδ hset hE hext validHeap small cells order count cover
    empty)
  have same : other = (decision,final,table) :=
    (Result.ok_injective (call.symm.trans again)).symm
  subst other
  rw [call,spec_ok]
  cases decision with
  | Err reason => exact found
  | Ok next => exact known

/-- **The checked `total` and what stops it.** `Lemma.Machine.total_with_host_spec` with the stop
of `TryTotalStop`: the stage of the call that stops and what it holds. There is no premise on the
work of the answer, on `TotalRoom` or on the size of an item of the memo. What the call returns is
what `total_with_host_spec` states. -/
theorem total_with_host_found (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    (access : TotalStorage host m live word entry place)
    (frames : FrameHost host m live cell word)
    (entries : FreshHost eval.outcome.Entry host m live item)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (small : CellsSmall heap)
    (fits : c.Fits) (precision : c.δ = δRust) (setup : Setup c c.ann) (law : TotalLaw c E) :
    eval.total_with_host host ctx heap state ⦃ r => match r.1 with
      | .Err reason => TryTotalStop host m word item c E heap prior reason
      | .Ok pair => TotalResult ctx r.2 c pair.1 heap ∧
          ∃ history, prior <+: history ∧ live pair.2 history ∧ Passed m history ⦄ := by
  unfold eval.total_with_host
  obtain ⟨check,start,status⟩ := start_room_spec hrep fits
  rw [start,bind_ok]
  cases check with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact TryTotalStop.cells status.1 status.2
  | Ok =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,HeapSpec.lift_ok]
  obtain ⟨⟨decision,h,s⟩,create,xs,cost,post⟩ := spec_imp_exists
    (total_instance access width here paid hrep hwf small status)
  simp only [create,bind_ok,uncurry]
  cases decision with
  | Err reason =>
    simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact TryTotalStop.root cost post
  | Ok inst =>
  obtain ⟨alive,pass,ext,len,wf,rep,valid⟩ := post
  obtain ⟨raw,atRoot,spec⟩ :=
    total_roots access frames width alive pass hrep hwf status fits setup len wf rep valid
  obtain ⟨⟨decision,h2,roots,s2⟩,build,post⟩ := spec_imp_exists spec
  simp only [bind_ok,atRoot,build,uncurry]
  cases decision with
  | Err reason =>
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    exact TryTotalStop.places (List.prefix_append _ _) pass len post
  | Ok =>
  obtain ⟨events,pre,alive2,pass2,ext2,len2,wf2,valid2,ps,order,count,cover⟩ := post
  have earlier : prior <+: events := (List.prefix_append _ _).trans pre
  obtain ⟨memo,empty,_⟩ := spec_imp_exists Lemma.Bytes.memo_new_slots_spec
  have init : eval.outcome.Memo.with_capacity roots.len = ok memo := empty
  obtain ⟨s3,⟨newMemo,alive3,pass3⟩ | ⟨reason,newMemo,failed⟩⟩ :=
    MemoSpec.checked_new width entries access.slots alive2 pass2 roots.len init
  · obtain ⟨⟨result,final,out⟩,call,post⟩ := spec_imp_exists
      (checked_total_run_found hS hC hdet access width alive3 pass3 hrep hwf fits precision setup law
        (HeapSpec.heapExtends_trans ext ext2) wf2 valid2 (by omega) order count cover init)
    simp only [bind_ok,newMemo,uncurry,call]
    cases result with
    | Err reason =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
      exact TryTotalStop.run (earlier.trans (List.prefix_append _ _)) pass3 post
    | Ok next =>
      obtain ⟨history,trace,aliveFinal,passFinal⟩ := post.1
      obtain ⟨suffix,rfl⟩ := trace.extends_prefix
      simp only [bind_ok,spec_ok]
      refine ⟨post.2,_,?_,aliveFinal,passFinal⟩
      exact (earlier.trans (List.prefix_append _ _)).trans (List.prefix_append _ suffix)
  · simp [newMemo,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    have rootsCount : roots.len.val ≤ rootMembers c := by
      dsimp only at order
      rw [alloc.vec.Vec.len_val]
      change roots.val.length ≤ _
      rw [order.length_eq]
      exact count
    exact TryTotalStop.memo earlier pass2 rootsCount failed

/-- `eval.try_total` and what stops it: `Lemma.Machine.checked_total_resume` with the stop of
`TryTotalStop`. -/
theorem try_total_found (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    (access : TotalStorage host m live word entry place)
    (frames : FrameHost host m live cell word)
    (entries : FreshHost eval.outcome.Entry host m live item)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hrep : CtxRep ctx heap c) (hwf : WfCtx ctx heap) (small : CellsSmall heap)
    (fits : c.Fits) (precision : c.δ = δRust) (setup : Setup c c.ann) (law : TotalLaw c E) :
    eval.try_total host ctx heap state ⦃ r => match r.1 with
      | .Err reason => TryTotalStop host m word item c E heap prior reason
      | .Ok memo => TotalResult ctx r.2 c memo heap ∧
          TotalContinuation host m live state prior ctx heap memo r.2 ⦄ := by
  obtain ⟨⟨decision,out⟩,call,post⟩ := spec_imp_exists (total_with_host_found hS hC hdet
    access frames entries width here paid hrep hwf small fits precision setup law)
  unfold eval.try_total
  simp only [call,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases decision with
  | Err reason =>
    simpa [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] using post
  | Ok pair =>
    obtain ⟨memo,next⟩ := pair
    obtain ⟨answer,history,pre,alive,pass⟩ := post
    simp only [bind_ok,spec_ok]
    exact ⟨answer,next,history,call,pre,alive,pass⟩

end Calls

section Runtime

/-- **The checked `total` after the root run or a selected family, with the cause of a stop.** The
premises are those of `Lemma.Proofs.checkedTotal`, and there is none on a size. The call gives the
memo of the answer for every place of the request with the state of the host that continues its
history, or it stops, and the stop names its stage and what the stage holds (`TryTotalStop`). A
stop for the indices is a check of a length that the run holds or a push whose index the machine
word does not hold (`TryTotalStop.index`). The answer `T` is named for its places and for the
bounds of the shapes of the writes; no work of `T` is compared in order to stop. -/
theorem tryTotal_cause {M : Type} {host : eval.storage.Storage M}
    {machine : Execution.Machine} {live : M → List Event → Prop}
    {word entry place cell item : Usize} {initial state : M} {prior events : List Event}
    {stack : eval.stacks.PlaceStack} {ctx : eval.context.Ctx}
    {heap : eval.heap.Heap} {c : Ctx} {memo : eval.outcome.Memo} {base : List Entry}
    (access : StackTotalStorage host machine live word entry place)
    (frames : FrameHost host machine live cell word)
    (entries : FreshHost eval.outcome.Entry host machine live item)
    (width : machine.bits = Usize.numBits) (here : live initial prior)
    (hist : StackHistory host (machine.after prior) initial false state stack events)
    (paid : Passed machine (prior ++ events)) (env : AnswerEnv ctx heap c memo base) :
    ∃ T, TotalLaw c T ∧ eval.try_total host ctx heap state ⦃ r => match r.1 with
      | .Err reason => TryTotalStop host machine word item c T heap (prior ++ events) reason
      | .Ok table => HeapExtends heap r.2 ∧
          (∃ es, AnswerEnv ctx r.2 c table es ∧ TotalLaw c es ∧
            ∀ roots, EvalLaw c roots → roots ⊆ es) ∧
          TotalContinuation host machine live state (prior ++ events) ctx heap table r.2 ⦄ := by
  obtain ⟨rep,wf,fits,precision,setup,_,_,small,_⟩ := env
  obtain ⟨T,law⟩ := setup.structural.total
  refine ⟨T,law,spec_mono (try_total_found stepRefines stepCursor_proof determinism
    access.toTotalStorage frames entries width (access.resume here hist) paid rep wf small fits
    precision setup law) ?_⟩
  rintro ⟨result,out⟩ post
  cases result with
  | Err reason => exact post
  | Ok table =>
    obtain ⟨⟨ext,⟨es,valid,total⟩,_⟩,continuation⟩ := post
    obtain ⟨ss,sweep⟩ := setup.structural.sweep
    exact ⟨ext,⟨es,valid,total,
      fun roots hr => List.Subset.trans (hr.in_sweep sweep) (sweep.in_total total)⟩,continuation⟩

end Runtime

end Lemma.Unbounded
