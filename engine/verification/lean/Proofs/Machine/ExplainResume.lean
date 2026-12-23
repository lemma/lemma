module
public import Proofs.Machine.Extend

/-! Continuation of a completed root evaluation. The host sees the state left
by the last root and the entire prefix before the first traversal event. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Ir.Execution

variable {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine} {initial : M}
    {ctx : eval.context.Ctx} {c : Ctx} {memo : eval.outcome.Memo}
    {es : List Entry} {heap : eval.heap.Heap} {π : Place} {W : Nat}
    {root : eval.outcome.Place} {prior : List Event} {reason : eval.storage.Stop}

def ExplainFailure (m : Execution.Machine) (prior : List Event) (reason : eval.storage.Stop) : Prop :=
  ∃ events cause, ResourceFailureAt m (prior ++ events) cause ∧
    match reason, cause with
    | .Refused, .refused _ | .Index, .index _ | .Layout, .layout _ => True
    | _, _ => False

/-- The failed allocation follows a successful, addressable prefix and
would have fit the machine's layout. No decision on another history
can justify this refusal. -/
theorem ExplainFailure.first_refused (paid : Passed m prior)
    (failure : ExplainFailure m prior .Refused) :
    ∃ before bytes, prior <+: before ∧ Passed m before ∧ bytes < 2 ^ (m.bits - 1) ∧
      m.grants before bytes = false := by
  obtain ⟨suffix,cause,failed,same⟩ := failure
  cases cause with
  | refused bytes =>
    obtain ⟨before,e,rest,_,check,passed⟩ := paid.failure_after.mpr failed
    rw [Event.check_after] at check
    cases e with
    | input => simp [Event.check] at check
    | index => simp [Event.check] at check
    | release => contradiction
    | allocate n =>
      by_cases fits : n < 2 ^ (m.bits - 1)
      · refine ⟨_,n,List.prefix_append prior before,paid.after_iff.mp passed,fits,?_⟩
        by_cases yes : m.grants (prior ++ before) n = true
        · simp [Event.check,fits,yes] at check
        · simpa using yes
      · simp [Event.check,fits] at check
  | _ => contradiction

private theorem from_growth {events : List Event} (passed : Passed m prior)
    (stop : PlanRoom.GrowthStop (m.after prior) events reason) : ExplainFailure m prior reason := by
  cases reason <;> simp only [PlanRoom.GrowthStop] at stop
  all_goals
    obtain ⟨bytes,cause⟩ := stop
    exact ⟨events,_,passed.failure_after.mp cause,trivial⟩

private theorem from_append {events : List Event} {stride : Usize} {n : Nat}
    (passed : Passed m prior)
    (stop : ∀ rest, ResourceFailureAt (m.after prior) (events ++ rest) (stopAt n stride reason)) :
    ExplainFailure m prior reason := by
  refine ⟨events,stopAt n stride reason,passed.failure_after.mp (by simpa using stop []),?_⟩
  cases reason <;> trivial

theorem VisitStop.from_prefix {tracing : Bool} (passed : Passed m prior)
    (failed : VisitStop host (m.after prior) initial es W reason tracing) :
    Stopped W reason ∨ ExplainFailure m prior reason := by
  rcases failed with size | (stack | memo | step) | ⟨_,save⟩
  · exact .inl size
  · obtain ⟨_,_,_,_,_,_,_,stop⟩ := stack
    exact .inr (from_append passed stop)
  · obtain ⟨_,_,_,_,_,_,_,_,_,stop⟩ := memo
    exact .inr (from_growth passed stop)
  · obtain ⟨_,_,_,_,_,_,_,_,_,stop⟩ := step
    exact .inr (from_growth passed stop)
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,stop⟩ := save
    exact .inr (from_append passed stop)

def ExplainFrom (host : eval.storage.Storage M) (m : Execution.Machine)
    (initial : M) (prior : List Event) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) (memo : eval.outcome.Memo) (es : List Entry)
    (root : eval.outcome.Place) (π : Place) : Prop :=
  ∀ {live : M → List Event → Prop} {word entry : Usize},
    ExplanationHost host (m.after prior) initial (fun s xs => live s (prior ++ xs)) word entry →
    ∃ r replay, eval.try_explain host ctx heap memo root initial = ok (r,replay) ∧
      HeapExtends heap replay ∧ WfHeap ctx.program.exprs.nodes.val replay ∧
      match r with
      | .Err reason => Stopped (heap.cells.val.length + machineWork c es) reason ∨
          ExplainFailure m prior reason
      | .Ok xs => CellsSmall replay ∧ xs.val.length ≤ es.length ∧
          (∃ entries, List.Forall₂ (ExplainedRep ctx.program.exprs.nodes.val replay) xs.val entries ∧
            ExplainLaw c π entries) ∧
          ∃ state stack visits next, StackHistory host (m.after prior) initial true state stack visits ∧
            let history := prior ++ (visits ++ explanationOutput xs.val.length word.val entry.val)
            live next history ∧ Passed m history

theorem CheckedExplanation.from_prefix
    (checked : CheckedExplanation ctx heap c memo es root π (heap.cells.val.length + machineWork c es))
    (host : eval.storage.Storage M) (initial : M) (passed : Passed m prior)
    (width : m.bits = Usize.numBits) :
    ExplainFrom host m initial prior ctx heap c memo es root π := by
  intro live word entry physical
  obtain ⟨r,replay,call,ext,wf,result⟩ := checked physical width
  refine ⟨r,replay,call,ext,wf,?_⟩
  cases r with
  | Err reason =>
    rcases result with stop | stop
    · exact stop.from_prefix passed
    obtain ⟨_,_,_,_,_,_,_,_,failure⟩ := stop
    exact .inr (from_growth passed failure)
  | Ok xs =>
    obtain ⟨small,count,semantic,_,_,_,visits,_,_,hist,_,here,okEvents⟩ := result
    exact ⟨small,count,semantic,_,_,visits,_,hist,here,passed.after_iff.mp okEvents⟩

/-- The caller need only grant extensions of the history it has already
paid for. The trace includes the reads copied into the final result. -/
theorem explain_after_granted (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c)
    (env : AnswerEnv ctx heap c memo es)
    (allEntries : ∀ i e, es[i]? = some e → PlacedIn c es e.place ∨ ReadLater es i)
    (rep : PlaceRep ctx.program.exprs.nodes.val heap root π) (member : HasEntry es π)
    {live : M → List Event → Prop} {word entry : Usize}
    (physical : ExplanationHost host (m.after prior) initial (fun s xs => live s (prior ++ xs)) word entry)
    (width : m.bits = Usize.numBits)
    (room : VisitRoom host (m.after prior) initial c es (heap.cells.val.length + machineWork c es))
    (grant : ∀ history bytes, prior <+: history → m.grants history bytes = true) :
    ∃ xs replay, eval.try_explain host ctx heap memo root initial = ok (.Ok xs,replay) ∧
      HeapExtends heap replay ∧ WfHeap ctx.program.exprs.nodes.val replay ∧
      ExplanationOk host (m.after prior) initial (fun s events => live s (prior ++ events))
        word.val entry.val ctx c memo es π replay xs := by
  obtain ⟨_,_,_,_,checked⟩ := spec_imp_exists (explain_answer hS hC hdet env allEntries rep member)
  exact checked.granted physical width room (fun suffix bytes =>
    grant (prior ++ suffix) bytes (List.prefix_append _ _))

def ExplainsRoots (host : eval.storage.Storage M) (m : Execution.Machine)
    (initial : M) (prior : List Event) (ctx : eval.context.Ctx) (heap : eval.heap.Heap)
    (c : Ctx) : Prop :=
  ∀ {memo : eval.outcome.Memo} {roots : alloc.vec.Vec eval.outcome.Place}
    {finished : eval.heap.Heap},
    eval.evaluate_reserved host ctx heap initial = ok (.Ok (memo,roots),finished) →
    ∃ start final events es,
      eval.stacks.PlaceStack.new = ok start ∧
      eval.evaluate_roots (eval.stacks.CheckedStack.Insts.Lemma_irEvalStacksWorkStack host)
        ctx heap ⟨start,initial⟩ = ok (.Ok (memo,roots),finished,final) ∧
      StackHistory host (m.after prior) initial false final.host final.stack events ∧
      Passed m (prior ++ events) ∧ EvalLaw c es ∧
      ∀ place π, PlaceRep ctx.program.exprs.nodes.val finished place π → c.RootPlace π →
        ExplainFrom host m final.host (prior ++ events) ctx finished c memo es place π

/-- A successful checked run exposes its actual terminal storage, even
when some roots reused previously computed entries. -/
theorem RootRun.explain {E : List Entry} (run : RootRun host m initial prior ctx heap c E)
    (width : m.bits = Usize.numBits)
    (hS : StepRefines) (hC : StepCursor) (hdet : ∀ c, Determinism c) :
    ExplainsRoots host m initial prior ctx heap c := by
  intro memo roots finished call
  unfold RootRun at run
  rw [call,spec_ok] at run
  obtain ⟨⟨start,final,events,new,rootsRun,hist,passed⟩,es,_,_,_,env,law,_⟩ := run
  refine ⟨start,final,events,es,new,rootsRun,hist,passed,law,?_⟩
  intro place π rep root
  obtain ⟨_,_,_,_,checked⟩ := spec_imp_exists (explain_eval hS hC hdet env law rep (law.2.1 π root))
  exact checked.from_prefix host final.host passed width

end Lemma.Machine
