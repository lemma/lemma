module
public import Proofs.Machine.ExplainChecked

/-! What `explain` holds when it stops, said of the memo and the heap of the call and not of the
work of an answer.

A stop for the indices (`Stop::Index`) is a check of `core/eval/storage.rs` (`room`, `step_room`,
`keys_room`) that `place_room` makes before the rule of an entry of the memo, or a check of that
rule (`ExplainHeld`). A stop for a layout or a refusal (`Stop::Layout`, `Stop::Refused`) is a
request for storage of the call (`ExplainStorageStop`). No statement of this file has a premise on the
work of an answer, on room or on a layout. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Unbounded

open Lemma.Link Lemma.Ir Lemma.Machine

/-- What `explain` holds at the check that stops it for the indices. `es` are the entries of the
memo that the call is given, and `heap` is the heap that the call returns, which is the heap of
the run at the check. Either the cells of the heap are more than an eighth of the indices
(`storage::room` of `heap.cells.len()`), or the check is of the rule of an entry `e` of the memo:

* `PlaceRoomStop`, the checks of `place_room` before the rule: the cells of the heap against an
  eighth of the indices, the entries of the memo against a 64th, the rows of the operand of a
  `unique` or an `index` against an eighth divided by one more than the longest key of the
  program, the elements of the two lists of an `append` together against a 64th;
* the checks of the rule: the places that the rule reads and the cost of the value that the
  request supplies at the place (`suppliedCost`), together against a 64th of the indices. This is
  the figure of the one place, as the lemma of the rule states it (`explain_step`); the Rust
  compares its parts one by one (`core/eval/request.rs`, `core/eval/paths.rs`).

No count of an answer other than the memo of the call is compared, and no product of two counts. -/
def ExplainHeld (c : Ctx) (es : List Entry) (heap : eval.heap.Heap) : Prop :=
  heapRoom < heap.cells.val.length ∨
    ∃ e ∈ es, PlaceRoomStop c es e.place heap ∨
      stepRoom < e.reads.length + suppliedCost c e.place

/-- The check of the cells of the heap. -/
theorem ExplainHeld.cells {c : Ctx} {es : List Entry} {heap : eval.heap.Heap}
    (large : heapRoom < heap.cells.val.length) : ExplainHeld c es heap :=
  .inl large

/-- A check of `place_room` before the rule of an entry of the memo. -/
theorem ExplainHeld.room {c : Ctx} {es : List Entry} {heap : eval.heap.Heap} {e : Entry}
    (mem : e ∈ es) (stop : PlaceRoomStop c es e.place heap) : ExplainHeld c es heap :=
  .inr ⟨e, mem, .inl stop⟩

/-- A check of the rule of an entry of the memo. -/
theorem ExplainHeld.rule {c : Ctx} {es : List Entry} {heap : eval.heap.Heap} {e : Entry}
    (mem : e ∈ es) (stop : stepRoom < e.reads.length + suppliedCost c e.place) :
    ExplainHeld c es heap :=
  .inr ⟨e, mem, .inr stop⟩

/-- The check of the stack of the walk (`storage::room` of its height, in `schedule`): the stack
holds entries of the memo, each once, so the entries of the memo are more than an eighth of the
indices, and so more than a 64th. -/
theorem ExplainHeld.entries {c : Ctx} {es : List Entry} {heap : eval.heap.Heap}
    (large : heapRoom < es.length) : ExplainHeld c es heap := by
  have pos : 0 < es.length := by omega
  obtain ⟨e, mem⟩ := List.exists_mem_of_length_pos pos
  have small : stepRoom < es.length := by omega
  exact .inr ⟨e, mem, .inl (.inr (.inl small))⟩

/-- A stop of the checked `explain` at a request for storage of the call. Each case names the
state of the host and the history of the call at the request, the vector that grows and the
first event of the request that the machine does not meet:

* the stack of the walk, the memo of the places seen, or a vector that the rule of an entry of the
  memo writes (`StackStop`, `MemoStop`, `StepStop`);
* the indices or the reads that the walk keeps for each entry (`RetainStop`);
* the three vectors of the result (`FinishStop`).

`W` bounds the writes of the rule in `StepStop`; it is no premise. -/
def ExplainStorageStop {M : Type} (host : eval.storage.Storage M) (m : Execution.Machine) (initial : M)
    (memo : eval.outcome.Memo) (es : List Entry) (W word entry : Nat)
    (reason : eval.storage.Stop) : Prop :=
  (Execution.StackStop host m initial es.length reason true ∨
    Execution.MemoStop host m initial es.length reason true ∨
    Execution.StepStop host m initial es W reason true) ∨
  Execution.RetainStop host m initial es.length reason ∨
  FinishStop host m initial memo es.length word entry reason

/-- A stop of the checked `explain` that is not for the indices is a request for storage of the
call. -/
theorem ExplainStorageStop.of_other {M : Type} {host : eval.storage.Storage M} {m : Execution.Machine}
    {initial : M} {memo : eval.outcome.Memo} {c : Ctx} {es : List Entry} {W word entry : Nat}
    {reason : eval.storage.Stop} {heap : eval.heap.Heap}
    (stop : (reason = .Index ∧ ExplainHeld c es heap) ∨
      ExplainStorageStop host m initial memo es W word entry reason)
    (other : reason ≠ .Index) : ExplainStorageStop host m initial memo es W word entry reason :=
  stop.resolve_left fun held => other held.1

end Lemma.Unbounded
