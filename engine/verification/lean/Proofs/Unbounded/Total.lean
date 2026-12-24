module
public import Proofs.Runtime
public import Proofs.Unbounded.EvalHeld

/-! `total` without a premise on a size: the direct call `eval.total` and the checked call
`eval.try_total`, for every program that `plan` accepts and every request that `intake` takes.

No statement of this file has a premise on the work of an answer, on room (`TotalRoom`), on a
layout (`StepLayout`) or on addressable events. The premises are those of `admitted_total` and of
`checkedTotal` (`Proofs/Runtime.lean`): the representation of the context, the heap and the memo,
and the contract of the host.

* `total_ends`, `tryTotal_ends`: the call returns. It gives the memo of the answer for every place
  of the request, or a stop. A stop of the direct call is for the indices. A refusal of the checked
  call is of an allocation below half of the address space that the machine denies after the
  history of the call.
* `totalClause_index`, `totalClause_layout`: the clause `ExplainFailure` of `checkedTotal` holds of
  every machine and every history for a stop that is not a refusal, so it names no cause there.
* `FoundTotal`: what a run of `total` has found when it stops, said of what the run holds.
  `total_found` (`Proofs/Unbounded/TotalRunFound.lean`) proves it of a stop of the direct call. -/

@[expose] public section

open Lemma.Link Lemma.Ir Lemma.Proofs

namespace Lemma.Unbounded

open Aeneas Aeneas.Std Result WP Execution Lemma.Machine in
/-- The clause of `checkedTotal` for a stop for the indices holds of every machine and every
history that the machine met: an index that the word does not hold can always be named. So the
clause says nothing of the run there. -/
theorem totalClause_index (m : Execution.Machine) (prior : List Event) (paid : Passed m prior) :
    ExplainFailure m prior .Index := by
  refine ⟨[.index (2 ^ m.bits)], .index (2 ^ m.bits), ⟨prior, .index (2 ^ m.bits), [], rfl, ?_, paid⟩, trivial⟩
  simp [Event.check]

open Aeneas Aeneas.Std Result WP Execution Lemma.Machine in
/-- The clause of `checkedTotal` for a layout stop holds of every machine and every history that
the machine met: a request of the whole address space can always be named. So the clause says
nothing of the run there. -/
theorem totalClause_layout (m : Execution.Machine) (prior : List Event) (paid : Passed m prior) :
    ExplainFailure m prior .Layout := by
  refine ⟨[.allocate (2 ^ m.bits)], .layout (2 ^ m.bits), ⟨prior, .allocate (2 ^ m.bits), [], rfl, ?_, paid⟩, trivial⟩
  have h : ¬ 2 ^ m.bits < 2 ^ (m.bits - 1) :=
    Nat.not_lt.mpr (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  simp [Event.check, h]

open Aeneas Aeneas.Std Result in
/-- `total` of the Rust on any heap of an admitted request whose cells are small, at every size of
the request: the call returns. It gives the memo of the answer for every place of the request, in a
heap that extends the one it starts from, and that memo holds every entry of an evaluation; or it
gives a stop, and the stop is for the indices. There is no premise on the work of the answer. -/
theorem total_ends {d : PlanData} {ctx : eval.context.Ctx} {heap : eval.heap.Heap} {c : Ctx}
    (planRep : PlanRep d c.prog c.ann)
    (planned : plan.plan d.program d.annotations = ok (.Ok (.Ok ())))
    (lists : plan.input_lists.missing_list_fallback d.program d.annotations = ok (.Ok none))
    (rep : CtxRep ctx heap c) (wf : WfCtx ctx heap) (small : CellsSmall heap)
    (hc : c.Representable) (hd : c.δ = δRust)
    (intake : eval.intake.intake ctx heap = ok true) :
    ∃ r out, eval.total ctx heap = ok (r, out) ∧
      match r with
      | .Err reason => reason = .Index
      | .Ok memo => HeapExtends heap out ∧
          ∃ es, Lemma.Machine.AnswerEnv ctx out c memo es ∧ TotalLaw c es ∧
            ∀ roots, EvalLaw c roots → roots ⊆ es := by
  obtain ⟨-, setup⟩ := admitted_setup planRep planned lists rep wf hc intake
  have fits := admitted_fits planRep planned hc
  obtain ⟨T, law⟩ := setup.structural.total
  obtain ⟨r, out, run, post⟩ := Lemma.Machine.total_from stepRefines stepCursor_proof determinism
    rep wf small fits hd setup law
  refine ⟨r, out, run, ?_⟩
  cases r with
  | Err reason => exact post.1
  | Ok memo =>
    obtain ⟨es, ext, env, total⟩ := post
    obtain ⟨ss, sweep⟩ := setup.structural.sweep
    exact ⟨ext, es, env, total,
      fun roots hr => List.Subset.trans (hr.in_sweep sweep) (sweep.in_total total)⟩

open Aeneas Aeneas.Std Result WP Execution Lemma.Machine in
/-- The checked `total` after the root run or a selected family, at every size of the request: the
call returns. It gives the memo of the answer for every place of the request with the state of the
host that continues its history, or it gives a stop. A refusal is of an allocation below half of
the address space that the machine denies at a history that it met and that extends the history of
the call. There is no premise on the work of the answer, on `TotalRoom` or on the size of an item
of the memo. -/
theorem tryTotal_ends {M : Type} {host : eval.storage.Storage M}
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
    ∃ r out, eval.try_total host ctx heap state = ok (r, out) ∧
      match r with
      | .Err reason => reason = .Refused →
          ∃ before bytes, prior ++ events <+: before ∧ Passed machine before ∧
            bytes < 2 ^ (machine.bits - 1) ∧ machine.grants before bytes = false
      | .Ok table => HeapExtends heap out ∧
          (∃ es, AnswerEnv ctx out c table es ∧ TotalLaw c es ∧
            ∀ roots, EvalLaw c roots → roots ⊆ es) ∧
          TotalContinuation host machine live state (prior ++ events) ctx heap table out := by
  obtain ⟨rep,wf,fits,precision,setup,_,_,small,_⟩ := env
  obtain ⟨T,law⟩ := setup.structural.total
  obtain ⟨⟨r,out⟩,call,post⟩ := spec_imp_exists (checked_total_resume stepRefines stepCursor_proof
    determinism access.toTotalStorage frames entries width (access.resume here hist) paid rep wf
    small fits precision setup law)
  refine ⟨r,out,call,?_⟩
  cases r with
  | Err reason =>
    intro refused
    subst refused
    rcases post.1 with limit | failed
    · exact absurd limit.1 (by intro eq; cases eq)
    · exact failed.first_refused paid
  | Ok table =>
    obtain ⟨⟨ext,⟨es,valid,total⟩,_⟩,continuation⟩ := post
    obtain ⟨ss,sweep⟩ := setup.structural.sweep
    exact ⟨ext,⟨es,valid,total,
      fun roots hr => List.Subset.trans (hr.in_sweep sweep) (sweep.in_total total)⟩,continuation⟩

open Lemma.Machine in
/-- What a run of `total` that started in the heap `start` has found when it stops, said of what
the run holds and not of the work of an answer. `E` is the answer for every place of the request.

* `Found` (`Proofs/Unbounded/EvalHeld.lean`): the cells of a heap of the run against an eighth of
  the indices, or a check of the rule of a place of `E`.
* A vector of places of `E` that the run holds has more than an eighth of the indices of elements
  (`storage::room` of its length): the queue of the places to visit, which holds a place once for
  each place that gives it (`run_total`, `core/eval/machine.rs`), the places that a rule or a value
  gives (`placed_from`), or the stack of the places whose rule waits. -/
def FoundTotal (c : Ctx) (E : List Entry) (start : eval.heap.Heap)
    (reason : eval.storage.Stop) : Prop :=
  Found c E start reason ∨
    (reason = .Index ∧ ∃ ps : List Place, (∀ π ∈ ps, ∃ e ∈ E, e.place = π) ∧
      heapRoom < ps.length)

open Lemma.Machine in
theorem FoundTotal.index {c : Ctx} {E : List Entry} {start : eval.heap.Heap}
    {reason : eval.storage.Stop} (found : FoundTotal c E start reason) : reason = .Index := by
  rcases found with found | found
  · exact found.1
  · exact found.1

end Lemma.Unbounded
