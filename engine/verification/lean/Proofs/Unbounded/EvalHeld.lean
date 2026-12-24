module
public import Proofs.Machine.PlaceRoom
public import Proofs.Machine.Run
public import Proofs.ExecutionContinuation

/-! What a run of the machine from the root places has found when it stops for the indices
(`Stop::Index`), said of what the run holds and not of the work of an answer.

The checks are those of `core/eval/storage.rs` (`room`, `step_room`, `keys_room`) that
`place_room` makes before every rule (`core/eval/machine.rs`), and those of the rule itself. No
statement of this file has a premise on the work of an answer, on room or on a layout. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Unbounded

open Lemma.Link Lemma.Link.Lists Lemma.Ir Lemma.Machine

/-- A run that started in the heap `start` stops for the indices, and this is what it holds at the
check that stops it. `heap` is the heap of the run at the check; it extends `start`. Either its
cells are more than an eighth of the indices (`storage::room` of `heap.cells.len()`), or the memo
of the run holds the entries `es`, an answer of places of the answer of reference `E`, and the
check is of the rule of the place of an entry `e` of `E`:

* `PlaceRoomStop`, the checks of `place_room` before the rule: the cells of the heap against an
  eighth of the indices, the entries of the memo against a 64th, the rows of the operand of a
  `unique` or an `index` against an eighth divided by one more than the longest key of the
  program, the elements of the two lists of an `append` together against a 64th;
* the checks of the rule: the places that the rule reads and the cost of the value that the
  request supplies at the place (`suppliedCost`), together against a 64th of the indices. This is
  the figure of the one place, as the lemmas of the rules state it (`NamedStepPost`); the Rust
  compares its parts one by one (`core/eval/request.rs`, `core/eval/paths.rs`).

`E` is named for the places only: no count of `E` is compared. -/
def Found (c : Ctx) (E : List Entry) (start : eval.heap.Heap) (reason : eval.storage.Stop) :
    Prop :=
  reason = .Index ∧ ∃ heap : eval.heap.Heap, HeapExtends start heap ∧
    (heapRoom < heap.cells.val.length ∨
      ∃ (es : List Entry) (e : Entry), IsAnswer c es ∧
        (∀ x ∈ es, ∃ x' ∈ E, x'.place = x.place) ∧ e ∈ E ∧
        (PlaceRoomStop c es e.place heap ∨
          stepRoom < e.reads.length + suppliedCost c e.place))

theorem Found.index {c : Ctx} {E : List Entry} {start : eval.heap.Heap}
    {reason : eval.storage.Stop} (found : Found c E start reason) : reason = .Index :=
  found.1

/-- What a run from a later heap has found, a run from an earlier heap has found. -/
theorem Found.from {c : Ctx} {E : List Entry} {start later : eval.heap.Heap}
    {reason : eval.storage.Stop} (ext : HeapExtends start later)
    (found : Found c E later reason) : Found c E start reason := by
  obtain ⟨kind, heap, grown, what⟩ := found
  exact ⟨kind, heap, HeapSpec.heapExtends_trans ext grown, what⟩

/-- The check of the cells of the heap of the call (`start_room`). -/
theorem Found.cells {c : Ctx} {E : List Entry} {start : eval.heap.Heap}
    {reason : eval.storage.Stop} (kind : reason = .Index)
    (large : heapRoom < start.cells.val.length) : Found c E start reason :=
  ⟨kind, start, HeapSpec.heapExtends_refl _, .inl large⟩

/-- A check of `place_room` before the rule of a place of `E`. -/
theorem Found.room {c : Ctx} {E es : List Entry} {start heap : eval.heap.Heap}
    {reason : eval.storage.Stop} {e : Entry} {π : Place} (kind : reason = .Index)
    (ext : HeapExtends start heap) (answer : IsAnswer c es)
    (sub : ∀ x ∈ es, ∃ x' ∈ E, x'.place = x.place) (mem : e ∈ E) (place : e.place = π)
    (stop : PlaceRoomStop c es π heap) : Found c E start reason := by
  subst place
  exact ⟨kind, heap, ext, .inr ⟨es, e, answer, sub, mem, .inl stop⟩⟩

/-- A check of the rule of a place of `E`. -/
theorem Found.rule {c : Ctx} {E es : List Entry} {start heap : eval.heap.Heap}
    {reason : eval.storage.Stop} {e : Entry} {π : Place} (kind : reason = .Index)
    (ext : HeapExtends start heap) (answer : IsAnswer c es)
    (sub : ∀ x ∈ es, ∃ x' ∈ E, x'.place = x.place) (mem : e ∈ E) (place : e.place = π)
    (stop : stepRoom < e.reads.length + suppliedCost c π) : Found c E start reason := by
  subst place
  exact ⟨kind, heap, ext, .inr ⟨es, e, answer, sub, mem, .inr stop⟩⟩

open Lemma.Ir.Execution in
/-- A refused allocation is a request of the history: an allocation of `bytes`, below half of the
address space, after events that the machine all met, which the host denied at that history. -/
theorem refused_names {m : Execution.Machine} {history : List Execution.Event} {bytes : Nat}
    (failed : Execution.ResourceFailureAt m history (.refused bytes)) :
    ∃ before after : List Execution.Event,
      history = before ++ Execution.Event.allocate bytes :: after ∧ Execution.Passed m before ∧
      bytes < 2 ^ (m.bits - 1) ∧ m.grants before bytes = false := by
  obtain ⟨before, e, after, eq, check, passed⟩ := failed
  cases e with
  | input => simp [Event.check] at check
  | index => simp [Event.check] at check
  | release => contradiction
  | allocate n =>
    by_cases fits : n < 2 ^ (m.bits - 1)
    · by_cases yes : m.grants before n = true
      · simp [Event.check, fits, yes] at check
      · have same : n = bytes := by simpa [Event.check, fits, yes] using check
        subst same
        exact ⟨before, after, eq, passed, fits, by simpa using yes⟩
    · simp [Event.check, fits] at check

open Lemma.Ir.Execution in
/-- A layout stop is a request of the history: an allocation of `bytes`, after events that the
machine all met, and `bytes` is at least half of the address space. The host is not asked. -/
theorem layout_names {m : Execution.Machine} {history : List Execution.Event} {bytes : Nat}
    (failed : Execution.ResourceFailureAt m history (.layout bytes)) :
    ∃ before after : List Execution.Event,
      history = before ++ Execution.Event.allocate bytes :: after ∧ Execution.Passed m before ∧
      2 ^ (m.bits - 1) ≤ bytes := by
  obtain ⟨before, e, after, eq, check, passed⟩ := failed
  cases e with
  | input => simp [Event.check] at check
  | index => simp [Event.check] at check
  | release => contradiction
  | allocate n =>
    by_cases fits : n < 2 ^ (m.bits - 1)
    · by_cases yes : m.grants before n = true
      · simp [Event.check, fits, yes] at check
      · simp [Event.check, fits, yes] at check
    · have same : n = bytes := by simpa [Event.check, fits] using check
      subst same
      exact ⟨before, after, eq, passed, Nat.le_of_not_lt fits⟩

/-- The cause of a layout stop is an allocation of at least half of the address space: a byte
count that the run asks, and no figure of work. -/
theorem layout_cause {m : Lemma.Ir.Execution.Machine} {events : List Lemma.Ir.Execution.Event}
    {bytes : Nat}
    (h : Lemma.Ir.Execution.ResourceFailureAt m events (.layout bytes)) :
    2 ^ (m.bits - 1) ≤ bytes := by
  obtain ⟨prior, e, rest, _, hc, _⟩ := h
  cases e with
  | input n => simp only [Lemma.Ir.Execution.Event.check] at hc; split at hc <;> cases hc
  | index n => simp only [Lemma.Ir.Execution.Event.check] at hc; split at hc <;> cases hc
  | release n => cases hc
  | allocate n =>
    simp only [Lemma.Ir.Execution.Event.check] at hc
    split at hc
    · split at hc <;> cases hc
    · cases hc; omega

/-- The cause of an index stop of a request is a number that the machine word does not hold. -/
theorem index_cause {m : Lemma.Ir.Execution.Machine} {events : List Lemma.Ir.Execution.Event}
    {n : Nat}
    (h : Lemma.Ir.Execution.ResourceFailureAt m events (.index n)) : 2 ^ m.bits ≤ n := by
  obtain ⟨prior, e, rest, _, hc, _⟩ := h
  cases e with
  | input k => simp only [Lemma.Ir.Execution.Event.check] at hc; split at hc <;> cases hc
  | release k => cases hc
  | allocate k =>
    simp only [Lemma.Ir.Execution.Event.check] at hc
    split at hc
    · split at hc <;> cases hc
    · cases hc
  | index k =>
    simp only [Lemma.Ir.Execution.Event.check] at hc
    split at hc
    · cases hc
    · cases hc; omega

end Lemma.Unbounded
