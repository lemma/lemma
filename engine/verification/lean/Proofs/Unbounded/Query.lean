module
public import Proofs.Simulation.Public
public import Proofs.Asked.Answer

/-! The checked `query` and `required` with no premise on a size.

The premises say what the Rust data stand for (`QueryInputs`) and that the host answers for the
vectors of the evaluation (`QueryHost`). None is a premise on the work of a call, on the cells of
the heap, on a layout, on the bytes of a buffer or on what the host grants.

- `try_query_ends`: `query` returns. It gives the graphs of `Open` and `Known`, or it stops.
- `try_required_ends`: `required` returns. It gives the keys of `Required`, or it stops.
- `try_query_refused_call`, `try_required_refused_call`: a stop for a refusal is a call of `grow` that
  the host answers with `false`.

`Stopped` says of a stop for a refusal or for a layout which allocation of the call it is. A stop
for the indices leaves the host live, and the machine word does not hold 64 times the cells of the
heap with the work of the call (`queryCost`, `requiredCost`). The cost is a conclusion there and no
premise.

The proof is in `Proofs/Simulation`: the checked call and the direct call run the same generic
functions, and each function of the checked run ends next to the function of the direct run. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.PlanRoom
open Lemma.Ir.Execution Lemma.Link.QueryContract

namespace Lemma.Unbounded

open Lemma.Ir

variable {M : Type} {host : eval.storage.Storage M} {m : Lemma.Ir.Execution.Machine}
  {live : M → List Event → Prop}

/-- The host answers for the vectors of the evaluation, of `query` and of `required`, with the element
sizes that it reports. -/
structure QueryHost {s : InferenceLayout} {a : StrictAbi s} {t : TableAbi}
    (strict : StrictVectors host m live a) (b : DependencyMachine host m live) (d : DependencyAbi)
    (g : GraphAbi) (i : InferenceLayout) : Prop where
  tables : TableVectors strict.strict t
  steps : DependencyVectors b d
  graphs : GraphVectors b g
  measures : MeasureVectors b g i

theorem QueryHost.hosted {s : InferenceLayout} {a : StrictAbi s} {t : TableAbi}
    {strict : StrictVectors host m live a} {b : DependencyMachine host m live} {d : DependencyAbi}
    {g : GraphAbi} {i : InferenceLayout} (h : QueryHost (t := t) strict b d g i) :
    Simulation.Hosted host m live where
  width := b.width
  machine := ⟨b⟩
  bool := ⟨_,h.steps.flags⟩
  limb := ⟨_,strict.words⟩
  word := ⟨_,h.tables.words⟩
  index := ⟨_,h.tables.links⟩
  pair := ⟨_,h.tables.pairs⟩
  exponent := ⟨_,strict.exponents⟩
  dimension := let ⟨n,_,v⟩ := strict.dimensions; ⟨n,v⟩
  wide := ⟨_,strict.wide⟩
  triple := ⟨_,h.steps.factors⟩
  term := ⟨_,strict.terms⟩
  terms := ⟨_,strict.rows⟩
  words := ⟨_,strict.idHeaders⟩
  limbs := ⟨_,strict.wordHeaders⟩
  dimensions := ⟨_,strict.dimHeaders⟩
  key := let ⟨n,_,v⟩ := strict.keys; ⟨n,v⟩
  type := let ⟨n,_,v⟩ := strict.binders; ⟨n,v⟩
  rational := ⟨_,strict.rationals⟩
  cell := ⟨_,strict.heapStorage.cells⟩
  step := ⟨_,strict.steps⟩
  fact := ⟨_,strict.facts⟩
  entry := ⟨_,strict.entries⟩
  argument := ⟨_,strict.args⟩
  arguments := ⟨_,strict.argHeaders⟩
  enclosing := ⟨_,strict.enclosing⟩
  enclosings := ⟨_,strict.enclosingHeaders⟩
  row := ⟨_,h.tables.rows⟩
  rows := ⟨_,h.tables.rowHeaders⟩
  registry := ⟨_,h.tables.indexes⟩
  item := ⟨_,h.tables.items⟩
  known := ⟨_,strict.known⟩
  found := ⟨_,strict.found⟩
  outcome := ⟨_,strict.values⟩
  place := ⟨_,strict.places⟩
  places := ⟨_,h.steps.headers⟩
  asked := ⟨_,h.steps.pairs⟩
  memo := ⟨_,h.steps.entries⟩
  record := ⟨_,h.steps.records⟩
  rep := ⟨_,h.steps.reps⟩
  set := ⟨_,h.graphs.sets⟩
  candidate := ⟨_,h.steps.candidates⟩
  given := ⟨_,h.graphs.givens⟩
  keys := ⟨_,h.steps.keys⟩
  reached := ⟨_,h.steps.reached⟩
  walk := ⟨_,h.steps.walks⟩
  way := ⟨_,h.steps.ways⟩
  link := ⟨_,h.steps.links⟩
  edge := ⟨_,h.graphs.edges⟩
  pattern := ⟨_,h.graphs.pats⟩
  out := ⟨_,h.graphs.output⟩
  site := ⟨_,h.graphs.siteRows⟩
  sites := ⟨_,h.graphs.siteHeaders⟩
  integer := let ⟨n,_,v⟩ := h.measures.coefficients; ⟨n,v⟩
  integers := ⟨_,h.measures.headers⟩
  pivot := let ⟨n,_,v⟩ := h.measures.pivots; ⟨n,v⟩

/-- A stop at an allocation of the call. `writes` are the events of the call after `prior`. The
machine met every event before the allocation. For a refusal the allocation is below half of the
address space and the machine denied it at that history. For a layout it is at least half of the
address space. -/
def Stopped (m : Lemma.Ir.Execution.Machine) (prior writes : List Event)
    (reason : eval.storage.Stop) : Prop :=
  ∃ before bytes after, writes = before ++ .allocate bytes :: after ∧
    Passed m (prior ++ before) ∧
    ((reason = .Refused ∧ bytes < 2 ^ (m.bits - 1) ∧ m.grants (prior ++ before) bytes = false) ∨
      (reason = .Layout ∧ 2 ^ (m.bits - 1) ≤ bytes))

theorem Stopped.of_growth {prior writes : List Event} {reason : eval.storage.Stop}
    (failure : GrowthStop m (prior ++ writes) reason) (passed : Passed m prior) :
    Stopped m prior writes reason := by
  cases reason <;> simp only [GrowthStop] at failure
  all_goals
    obtain ⟨size,fail⟩ := failure
    obtain ⟨before,e,after,eq,check,met⟩ := passed.failure_after.mpr fail
    have earlier : Passed m (prior ++ before) := passed.after_iff.mp met
    cases e with
    | input => simp [Event.check] at check
    | index => simp [Event.check] at check
    | release => contradiction
    | allocate n =>
      rw [Event.check_after] at check
      refine ⟨before,n,after,eq,earlier,?_⟩
      by_cases small : n < 2 ^ (m.bits - 1)
      · by_cases yes : m.grants (prior ++ before) n = true
        · simp [Event.check,small,yes] at check
        · first
          | exact .inl ⟨rfl,small,by simpa using yes⟩
          | simp [Event.check,small,yes] at check
      · first
        | exact .inr ⟨rfl,Nat.le_of_not_lt small⟩
        | simp [Event.check,small] at check

/-- How a checked call ends. Either the machine met every event of the call and the host is live
after them: the call gives what `Good` says, or it stops for the indices and `large` holds. Or the
call stops at one of its allocations. -/
def Ends (m : Lemma.Ir.Execution.Machine) (live : M → List Event → Prop) (prior : List Event)
    {α : Type} (Good : eval.heap.Heap → α → Prop) (large : Prop)
    (r : core.result.Result α eval.storage.Stop × eval.heap.Heap × M) : Prop :=
  ∃ writes,
    (live r.2.2 (prior ++ writes) ∧ Passed m (prior ++ writes) ∧
      ((∃ answer, r.1 = .Ok answer ∧ Good r.2.1 answer) ∨ (r.1 = .Err .Index ∧ large))) ∨
    ∃ reason, r.1 = .Err reason ∧ Stopped m prior writes reason

section Calls
variable {s : InferenceLayout} {a : StrictAbi s} {t : TableAbi}
  {strict : StrictVectors host m live a} {b : DependencyMachine host m live} {d : DependencyAbi}
  {g : GraphAbi} {i : InferenceLayout} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
  {memo : eval.outcome.Memo} {es : List Entry} {place : eval.outcome.Place} {π : Place}
  {state : M} {prior : List Event}

open Simulation in
private theorem ends {α : Type} {Good : eval.heap.Heap → α → Prop} {large : Prop}
    {call : Result (core.result.Result α eval.storage.Stop × eval.heap.Heap × M)}
    {direct : Result (core.result.Result α eval.storage.Stop × eval.heap.Heap)}
    {r : core.result.Result α eval.storage.Stop} {out : eval.heap.Heap} (paid : Passed m prior)
    (next : Sim m live prior call (Std.bind direct (uncurry fun r out => ok (r,out,()))))
    (run : direct = ok (r,out))
    (answer : match r with
      | .Ok x => Good out x
      | .Err reason => reason = .Index ∧ large) :
    call ⦃ r => Ends m live prior Good large r ⦄ := by
  obtain ⟨⟨r',out',last⟩,called,writes,ended⟩ := next (r,out,()) (by rw [run,bind_ok]; rfl)
  rw [called,spec_ok]
  refine ⟨writes,?_⟩
  rcases ended with ⟨pass,same⟩ | failed
  · simp only [Paired.rel] at same
    obtain ⟨rfl,rfl,here⟩ := same
    refine .inl ⟨here,pass,?_⟩
    cases r' with
    | Ok x => exact .inl ⟨x,rfl,answer⟩
    | Err reason => obtain ⟨rfl,h⟩ := answer; exact .inr ⟨rfl,h⟩
  · simp only [Stopping.stop,or_false] at failed
    obtain ⟨reason,eq,failed⟩ := failed
    exact .inr ⟨reason,eq,.of_growth failed paid⟩

/-- **The checked `query` ends at every size.** The call returns. It gives the graphs of
`Open` and `Known` (`QueryGood`), it stops for the indices when the machine word does not
hold 64 times the cells of the heap with `queryCost`, or it stops at an allocation that the machine
does not pass (`Stopped`). -/
theorem try_query_ends (h : QueryHost (t := t) strict b d g i)
    (inputs : QueryInputs ctx heap c memo es place π) (here : live state prior)
    (paid : Passed m prior) :
    eval.query.try_query host ctx heap memo place state ⦃ r =>
      Ends m live prior (fun _ => QueryGood c π)
        (2 ^ Usize.numBits ≤ 64 * (heap.cells.val.length + Lemma.Size.queryCost c π)) r ⦄ := by
  have := h.hosted
  obtain ⟨r,out,run,answer⟩ :=
    Simulation.Guarded.Lemma.Link.QueryContract.queryCorrect_holds ctx heap c memo es place π inputs
  refine ends paid (Simulation.query_ends paid here ctx heap memo place) run ?_
  cases r with
  | Ok => exact answer
  | Err reason =>
    refine ⟨answer,Nat.le_of_not_lt fun room => ?_⟩
    obtain ⟨_,eq⟩ := Simulation.Guarded.Lemma.Size.queryWork_holds ctx heap c memo es place π inputs
      room _ _ run
    cases eq

/-- **The checked `required` ends at every size.** The call returns. It gives the keys of `Required`
in the heap that it returns (`RequiredGood`), it stops for the indices when the machine word does not
hold 64 times the cells of the heap with `requiredCost`, or it stops at an allocation that the machine
does not pass (`Stopped`). -/
theorem try_required_ends (h : QueryHost (t := t) strict b d g i)
    (inputs : QueryInputs ctx heap c memo es place π) (here : live state prior)
    (paid : Passed m prior) :
    eval.query.try_required host ctx heap memo place state ⦃ r =>
      Ends m live prior (RequiredGood c π)
        (2 ^ Usize.numBits ≤ 64 * (heap.cells.val.length + Lemma.Size.requiredCost c π)) r ⦄ := by
  have := h.hosted
  obtain ⟨r,out,run,answer⟩ :=
    Simulation.Guarded.Lemma.Link.QueryContract.requiredCorrect_holds ctx heap c memo es place π inputs
  refine ends paid (Simulation.required_ends paid here ctx heap memo place) run ?_
  cases r with
  | Ok => exact answer
  | Err reason =>
    refine ⟨answer,Nat.le_of_not_lt fun room => ?_⟩
    obtain ⟨_,eq⟩ := Simulation.Guarded.Lemma.Size.requiredWork_holds ctx heap c memo es place π inputs
      room _ _ run
    cases eq

/-- The machine `asked` refuses only what the host refuses, so a stop of it for a refusal is a
refused call of the host. -/
private theorem refused {α : Type} {Good : eval.heap.Heap → α → Prop} {large : Prop}
    (passes : ∀ {s xs}, live s xs → Passed m xs)
    {r : core.result.Result α eval.storage.Stop × eval.heap.Heap × M}
    (ended : Ends (asked host m live state prior) (askedLive host m live state prior) prior Good
      large r) (stop : r.1 = .Err .Refused) :
    RefusedCall host m live state prior .Refused := by
  obtain ⟨writes,⟨_,_,⟨_,eq,_⟩ | ⟨eq,_⟩⟩ | ⟨reason,eq,before,bytes,_,_,_,kind⟩⟩ := ended
  · rw [stop] at eq; cases eq
  · rw [stop] at eq; cases eq
  · rw [stop] at eq
    cases eq
    rcases kind with ⟨_,_,no⟩ | ⟨eq,_⟩
    · obtain ⟨denied,s,⟨here,reached⟩,call⟩ := asked_refuses no
      exact ⟨rfl,s,_,bytes,reached,here,passes here,call,denied⟩
    · cases eq

private theorem asked_host {tables : TableVectors strict.strict t}
    {passes : ∀ {s xs}, live s xs → Passed m xs} {layout : ForwardLayout strict.strict}
    (h : QueryHost (t := t) strict (tables.machine strict.width passes layout) d g i) :
    QueryHost (t := t) (strict.asked (start := state) (prior := prior))
      (tables.asked.machine strict.width (fun active => asked_passed (passes active.1))
        layout.asked) d g i :=
  ⟨tables.asked,h.steps.asked rfl,h.graphs.asked rfl rfl rfl,h.measures.asked rfl rfl⟩

/-- **A refusal of `query` is a refused call of the host**, at every size. -/
theorem try_query_refused_call {tables : TableVectors strict.strict t}
    {passes : ∀ {s xs}, live s xs → Passed m xs} {layout : ForwardLayout strict.strict}
    (h : QueryHost (t := t) strict (tables.machine strict.width passes layout) d g i)
    (inputs : QueryInputs ctx heap c memo es place π) (here : live state prior) :
    eval.query.try_query host ctx heap memo place state ⦃ r =>
      r.1 = .Err .Refused → RefusedCall host m live state prior .Refused ⦄ :=
  spec_mono (try_query_ends (asked_host h) inputs ⟨here,.start⟩ (asked_passed (passes here)))
    fun _ ended => refused passes ended

/-- **A refusal of `required` is a refused call of the host**, at every size. -/
theorem try_required_refused_call {tables : TableVectors strict.strict t}
    {passes : ∀ {s xs}, live s xs → Passed m xs} {layout : ForwardLayout strict.strict}
    (h : QueryHost (t := t) strict (tables.machine strict.width passes layout) d g i)
    (inputs : QueryInputs ctx heap c memo es place π) (here : live state prior) :
    eval.query.try_required host ctx heap memo place state ⦃ r =>
      r.1 = .Err .Refused → RefusedCall host m live state prior .Refused ⦄ :=
  spec_mono (try_required_ends (asked_host h) inputs ⟨here,.start⟩ (asked_passed (passes here)))
    fun _ ended => refused passes ended

end Calls

end Lemma.Unbounded
