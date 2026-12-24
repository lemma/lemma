module
public import Proofs.Machine.QueueModel
public import Proofs.Unbounded.EvalRoots
public import Proofs.Unbounded.Total

/-! The models of the run of `total`, as `Lemma.Machine.TotalModel` and `Lemma.Machine.QueueModel`
have them, with the stop of a check kept as the check finds it (`FoundTotal`).

`TotalModelFound` and `QueueModelFound` name the context `c` and the heap `start` in which the run
of `total` starts, since `FoundTotal` is said of them. The work `W` stays a parameter: the bounds
of the writers and the budget of a visit use it. It appears in no stop. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Unbounded

open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Machine

/-- `Lemma.Machine.TotalModel` with the stop of a check kept as the check finds it: `limit` takes
`FoundTotal c E start` where the other takes `Stopped W`. A visit is of the context `c` and of a
heap that extends `start`. -/
structure TotalModelFound {M : Type} (ops : eval.machine.TotalHost M) (c : Ctx) (E : List Entry)
    (start : eval.heap.Heap) (W : Nat) where
  live : M → Prop
  blocked : eval.storage.Stop → Prop
  limit : ∀ {reason}, FoundTotal c E start reason → blocked reason
  rules : ∀ {state}, live state → ∀ {n}, n < Usize.max → n ≤ 2 * W →
    ∃ writer : PlaceWriter M n, Continues ops live blocked state writer
  bodies : ∀ {state}, live state → ∀ cells {places}, places < Usize.max →
    cells ≤ W → places ≤ 2 * W →
    ∃ writer : BodyWriter M cells places,
      Continues ops live blocked state writer.toPlaceWriter ∧ writer.rows = ops.steps_listsMapBufferInst
  values : ∀ {state}, live state → ∃ writer : SweepReader M W,
    Continues ops live blocked state writer.toPlaceWriter ∧ writer.frames = ops.cellsFrameBufferInst ∧
      writer.search = ops.contextSearchBufferInst
  visit : ∀ {state}, live state → ∀ (named : NamedModel) {ctx : eval.context.Ctx}
    {es0 : List Entry} {π0 : Place} {heap : eval.heap.Heap} {memo : eval.outcome.Memo}
    {root : eval.outcome.Place},
    (Determinism c) → (IsAnswer c E) →
    (∀ i e, E[i]? = some e → PlacedIn c E e.place ∨ ReadLater E i) →
    (∀ e ∈ E, e.outcome.DimBounded) → (NumsFit E) →
    (∀ e ∈ E, c.prog.HasExpr e.place.expr ∨ ∃ m u, e.place.expr = .sizeOf m u) →
    ∀ {rates : RunRates}, (rates.Valid c E) → (WorkFor c E W) →
    ∀ (trail : eval.machine.Trail), (trail.key.val = c.prog.maxKey) →
    (heap.cells.val.length + c.requestPaths + rates.entry * (E.length - es0.length) +
      rates.push * E.length + (rates.supplied - supSum c es0) ≤ W + named.size trail.named) →
    (AnswerEnv ctx heap c memo es0) →
    (∀ e ∈ es0, ∃ e' ∈ E, e'.place = e.place) →
    (PlaceRep ctx.program.exprs.nodes.val heap root π0) →
    (∃ (i : Nat) (e : Entry), E[i]? = some e ∧ e.place = π0) →
    (trail.keep = true → KeptRep ctx.program.exprs.nodes.val heap trail.reads es0) →
    (named.Inv ctx c heap (Memo.ofEntries es0) trail.named) →
    (HeapExtends start heap) →
    ops.visit state ctx heap memo trail root ⦃ r => match r.1 with
      | .Err reason => blocked reason
      | .Ok next => live next ∧ RunPost named ctx c E heap es0 π0 trail rates r.2 ⦄

/-- `Lemma.Machine.QueueModel` over `TotalModelFound`. `origin` is the heap in which the run of
`total` starts, the `start` of `TotalModelFound`. -/
structure QueueModelFound {M : Type} (ops : eval.machine.TotalHost M) (c : Ctx) (E : List Entry)
    (origin : eval.heap.Heap) (W : Nat) extends TotalModelFound ops c E origin W where
  start : ∀ {state empty}, live state → eval.table.KeyTable.new = ok empty →
    ops.tableIndexBufferInst.index state ⦃ r => match r.1 with
      | .Err reason => blocked reason
      | .Ok table => live r.2 ∧ table = empty ⦄
  mark : ∀ {state} {table out : eval.table.KeyTable} {key added},
    live state → table.entries.val.length ≤ E.length →
    table.insert key 0#usize = ok (added,out) →
    ops.tableIndexBufferInst.remember state table key 0#usize ⦃ r => match r.1 with
      | .Err reason => blocked reason
      | .Ok value => live r.2.1 ∧ value = added ∧ r.2.2 = out ⦄
  enqueue : ∀ {state}, live state → ∀ {bound}, bound ≤ W →
    ∃ writer : QueueWriter M bound, writer.slot = ops.plantypingSlotSelfPlaceInst ∧
      writer.live state ∧ (∀ s, writer.live s → live s) ∧
      ∀ reason, writer.failed reason → blocked reason

/-- The store of the work stack of the machine does not stop: `Lemma.Machine.keep_direct` for
every stop. -/
theorem keep_direct_any {T : Type} {bound : Nat} {blocked : eval.storage.Stop → Prop} :
    Lemma.Machine.Keeps boundedWork (eval.stacks.PlaceStack.Insts.Lemma_irPlanTypingSlot T)
      bound blocked := by
  intro s row value active lt room
  obtain ⟨out,call,eq⟩ := spec_imp_exists (alloc.vec.Vec.push_spec row value room)
  simp [eval.stacks.PlaceStack.Insts.Lemma_irPlanTypingSlot.store,
    plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot.store, call, eq, boundedWork]

/-- `run_place_on`, as `Lemma.Machine.run_place_on_spec` has it, in a heap that extends the heap
`start` of the run of `total`: a stop names what the run holds. It is a check of the run of the
place (`Found`), or the stack of the places whose rule waits holds more than an eighth of the
indices; the stack is below the places of `E`, so the places of `E` are more than that. -/
theorem run_place_on_found (named : NamedModel) {ctx : eval.context.Ctx} {c : Ctx}
    {E es0 : List Entry} {π0 : Place} {start heap : eval.heap.Heap} {memo : eval.outcome.Memo}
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
    (hninv : named.Inv ctx c heap (Memo.ofEntries es0) trail.named)
    (ext : HeapExtends start heap) :
    eval.machine.run_place_on ctx heap memo trail root ⦃ r =>
      match r.1 with
      | .Err reason => FoundTotal c E start reason
      | .Ok _ => RunPost named ctx c E heap es0 π0 trail rates r.2 ⦄ := by
  have stackStop : ∀ {reason : eval.storage.Stop}, boundedWork.failed E W reason →
      FoundTotal c E start reason := by
    intro reason stop
    refine Or.inr ⟨stop.1, E.map (·.place), ?_, ?_⟩
    · intro π mem
      obtain ⟨e, he, hp⟩ := List.mem_map.mp mem
      exact ⟨e, he, hp⟩
    · rw [List.length_map]
      exact stop.2
  have checkStop : ∀ {reason : eval.storage.Stop}, Found c E heap reason →
      FoundTotal c E start reason :=
    fun found => Or.inl (Found.from ext found)
  unfold eval.machine.run_place_on
  step with stack_new as ⟨stack, hs1, hs2, hs3⟩
  have hok0 : StackOk stack E.length := by
    refine ⟨?_, ?_⟩ <;> simp [hs2, hs3]
  refine spec_bind (run_on_stack_found named hdet hE hEall hDB hNum hHas valid hW trail hkey hbud
    henv hsub hroot hπ0 hkept hninv boundedWork (FoundTotal c E start)
    (fun stop => stackStop stop) (fun found => checkStop found)
    (fun _ => keep_direct_any) stack trivial hok0 hs2) ?_
  rintro ⟨result,h,m,tr,st⟩ post
  cases result with
  | Err reason =>
    apply (spec_ok _).mpr
    exact post
  | Ok => exact (spec_ok _).mpr post.1

/-- The direct host of `total`, as `Lemma.Machine.directTotal` has it, with the stop of a check
kept as the check finds it: the host stops for what `FoundTotal c E start` says and for nothing
else. -/
def directTotalFound (c : Ctx) (E : List Entry) (start : eval.heap.Heap) (W : Nat) :
    QueueModelFound plan.occurrences.Direct.Insts.Lemma_irEvalMachineTotalHost c E start W where
  live := fun _ => True
  blocked := FoundTotal c E start
  limit := id
  rules := fun _ _ _ _ => ⟨directWriter _,rfl,rfl,trivial,fun _ => trivial,False.elim⟩
  bodies := fun _ _ _ _ _ _ => ⟨directBodies _ _,⟨rfl,rfl,trivial,fun _ => trivial,False.elim⟩,rfl⟩
  values := fun _ => ⟨directReaderFor W,⟨rfl,rfl,trivial,fun _ => trivial,False.elim⟩,rfl,rfl⟩
  visit := by
    intro state active named ctx es π heap memo root hd he all db num has rates valid work
      trail key budget env sub rep member kept inv ext
    obtain ⟨⟨res,h,m,t⟩,call,post⟩ := spec_imp_exists
      (run_place_on_found named hd he all db num has valid work trail key budget env sub rep member
        kept inv ext)
    change plan.occurrences.Direct.Insts.Lemma_irEvalMachineTotalHost.visit _ _ _ _ _ _ ⦃ _ ⦄
    cases res <;> simpa [plan.occurrences.Direct.Insts.Lemma_irEvalMachineTotalHost.visit,
      call,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from] using post
  start := by
    intro state empty active call
    simp [
      plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.index,call]
  mark := by
    intro state table out key added active few call
    simp [
      plan.occurrences.Direct.Insts.Lemma_irEvalTableIndexBuffer.remember,call,uncurry]
  enqueue := fun _ _ _ => ⟨directQueue _,rfl,trivial,fun _ _ => trivial, fun _ => False.elim⟩

end Lemma.Unbounded
