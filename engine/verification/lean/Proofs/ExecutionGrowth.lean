module
public import Proofs.ExecutionStacks

/-! A checked append can fail for memory only at a required growth.
The host sees the index check and all the events of the caller. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP

namespace Lemma.Ir.Execution
open Lemma.eval Lemma.eval.storage

/-- A refusal at a vector growth means that the new length and the layout both fit,
the vector has no spare slot, and the host denied the required allocation. -/
theorem growth_refused_iff {m : Machine} {prior : List Event} (passed : Passed m prior)
    (n : Nat) (capacity stride : Usize) :
    ResourceFailureAt m
        (prior ++ .index n :: requested n stride (decide (capacity.val < n)))
        (.refused (n * stride.val)) ↔
      n < 2 ^ m.bits ∧ capacity.val < n ∧ n * stride.val < 2 ^ (m.bits - 1) ∧
        m.grants (prior ++ [.index n]) (n * stride.val) = false := by
  have before : Passed m ([] ++ prior) := by simpa using passed
  rw [← stopped_iff, checkFrom_append, before.resume, List.nil_append]
  by_cases index : n < 2 ^ m.bits
  · by_cases grow : capacity.val < n
    · by_cases layout : n * stride.val < 2 ^ (m.bits - 1)
      · cases grant : m.grants (prior ++ [.index n]) (n * stride.val) <;>
          simp [checkFrom, Event.check, index, requested, grow, layout, grant]
      · simp [checkFrom, Event.check, index, requested, grow, layout]
    · simp [checkFrom, Event.check, index, requested, grow]
  · simp [checkFrom, Event.check, index]

/-- The result identifies the first failure in the caller's history extended
by one growth. A slot that fits the existing capacity asks nothing of the host. -/
def Buffer.Decision {α : Type} (b : Buffer) (m : Machine) (prior : List Event)
    (index : Usize) (out : core.result.Result α Stop) : Prop :=
  let n := index.val + 1
  let history := prior ++ b.events index
  (out = .Err .Refused ↔ n < 2 ^ m.bits ∧ b.capacity.val < n ∧
    n * b.stride.val < 2 ^ (m.bits - 1) ∧
    m.grants (prior ++ [.index n]) (n * b.stride.val) = false) ∧
  (∀ cause, out = .Err cause ↔ ResourceFailureAt m history (stopAt n b.stride cause)) ∧
  ((∃ k, out = .Ok k) ↔ Passed m history)

private theorem exact_result {α : Type} {m : Machine} {history : List Event}
    {out : core.result.Result α Stop} {n : Nat} {stride : Usize}
    (result : match out with
      | .Ok _ => Passed m history
      | .Err s => ResourceFailureAt m history (stopAt n stride s)) :
    (∀ cause, out = .Err cause ↔ ResourceFailureAt m history (stopAt n stride cause)) ∧
    ((∃ k, out = .Ok k) ↔ Passed m history) := by
  have exactStop : ∀ cause, out = .Err cause ↔
      ResourceFailureAt m history (stopAt n stride cause) := by
    intro cause
    cases out with
    | Ok k =>
      have ok := passed_iff.mp result
      exact iff_of_false (by simp) (no_failure ok.1 ok.2 _)
    | Err s =>
      change ResourceFailureAt _ _ _ at result
      constructor
      · rintro ⟨⟩
        exact result
      · intro other
        have eq := result.unique other
        cases s <;> cases cause <;> first | rfl | cases eq
  refine ⟨exactStop, ?_⟩
  cases out with
  | Ok k => exact iff_of_true ⟨k,rfl⟩ result
  | Err s =>
    refine iff_of_false (by simp) fun ok => ?_
    have fit := passed_iff.mp ok
    exact no_failure fit.1 fit.2 _ ((exactStop s).mp rfl)

private theorem decision_of_events {α : Type} {m : Machine} {prior : List Event}
    {b : Buffer} {i : Usize} {out : core.result.Result α Stop}
    (passed : Passed m prior)
    (result : match out with
      | .Ok _ => Passed m (prior ++ b.events i)
      | .Err s => ResourceFailureAt m (prior ++ b.events i) (stopAt (i.val+1) b.stride s)) :
    b.Decision m prior i out := by
  have facts := exact_result (n := i.val+1) (stride := b.stride) (out := out)
    (m := m) (history := prior ++ b.events i) result
  exact ⟨(facts.1 .Refused).trans (growth_refused_iff passed _ b.capacity b.stride), facts⟩

variable {T M : Type} {host : Storage M} {state : M}
  {m : Machine} {prior : List Event} {b : Buffer}

/-- The runtime reserves the whole path and entry buffers with a count that
already fits a machine word. Only a growth can ask the host for storage. -/
theorem reserve_decision (cells : alloc.vec.Vec T) (count capacity stride : Usize)
    (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (layout : host.layout false state cells = ok ((capacity,stride),cells))
    (grant : capacity < count → count.val * stride.val < 2 ^ (m.bits - 1) →
      ∃ next, host.grow state cells count = ok (m.grants prior (count.val * stride.val),next,cells)) :
    let history := prior ++ requested count.val stride (decide (capacity < count))
    storage.reserve host state cells count ⦃ r =>
      (r.1 = .Err .Refused ↔ capacity < count ∧ count.val * stride.val < 2 ^ (m.bits-1) ∧
        m.grants prior (count.val * stride.val) = false) ∧
      (∀ cause, r.1 = .Err cause ↔ ResourceFailureAt m history (stopAt count.val stride cause)) ∧
      ((∃ k, r.1 = .Ok k) ↔ Passed m history) ⦄ := by
  dsimp only
  refine spec_mono (reserve_spec host state cells count capacity stride width layout grant) ?_
  rintro ⟨out,next,v⟩ post
  have info := reservation_spec passed width post.2.2
  have facts := exact_result (n := count.val) (stride := stride) (out := out) (m := m)
      (history := prior ++ requested count.val stride (decide (capacity < count))) (by
        cases out with
        | Ok => exact info
        | Err => simpa using info [])
  refine ⟨(facts.1 .Refused).trans ?_, facts⟩
  have before : Passed m ([] ++ prior) := by simpa using passed
  rw [← stopped_iff, checkFrom_append, before.resume, List.nil_append]
  by_cases grow : capacity < count
  · by_cases fits : count.val * stride.val < 2 ^ (m.bits - 1)
    · cases granted : m.grants prior (count.val * stride.val) <;>
        simp [checkFrom, Event.check, stopAt, requested, grow, fits, granted]
    · simp [checkFrom, Event.check, stopAt, requested, grow, fits]
  · simp [checkFrom, requested, grow]

theorem reserve_index_decision {cells : alloc.vec.Vec T} {index : Usize}
    (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (atIndex : b.At host state cells index m prior) :
    storage.reserve_index host state cells index ⦃ r => b.Decision m prior index r.1 ⦄ := by
  refine spec_mono (reserve_index_spec host state cells index b.capacity b.stride passed width
    atIndex.layout atIndex.grant) ?_
  rintro ⟨out,next,v⟩ post
  apply decision_of_events passed
  cases out with
  | Ok => exact post.2.2.1
  | Err => simpa [Buffer.events] using post.2 []

theorem append_decision {cells : alloc.vec.Vec T} (value : T)
    (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (atEnd : b.At host state cells cells.len m prior) :
    storage.append host state cells value ⦃ r => b.Decision m prior cells.len r.1 ⦄ := by
  refine spec_mono (append_spec host state cells value b.capacity b.stride passed width
    atEnd.layout atEnd.grant) ?_
  rintro ⟨out,next,v⟩ post
  apply decision_of_events passed
  cases out with
  | Ok => exact post.2.2.1
  | Err => simpa [Buffer.events] using post.2 []

theorem try_stack_push_decision {s : stacks.PlaceStack} (p : stacks.Pending)
    (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (live : s.top.val ≤ s.items.val.length)
    (atTop : b.At host state s.items s.top m prior) :
    stacks.PlaceStack.try_push host s state p ⦃ r => b.Decision m prior s.top r.1 ⦄ := by
  refine spec_mono (try_stack_push_spec host state s p b passed width live atTop) ?_
  rintro ⟨out,t,next⟩ post
  apply decision_of_events passed
  cases out with
  | Ok => exact post.2.2.2.2.1
  | Err => simpa using post.2 []

theorem try_idstack_push_decision {s : stacks.IdStack} (x : Usize)
    (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (live : s.top.val ≤ s.items.val.length)
    (atTop : b.At host state s.items s.top m prior) :
    stacks.IdStack.try_push host s state x ⦃ r => b.Decision m prior s.top r.1 ⦄ := by
  refine spec_mono (try_idstack_push_spec host state s x b passed width live atTop) ?_
  rintro ⟨out,t,next⟩ post
  apply decision_of_events passed
  cases out with
  | Ok => exact post.2.2.2.2.1
  | Err => simpa using post.2 []

/-- The runtime supplies a key in two stages. The first reservation can change
the history seen by the second one. A refusal is exactly a denied allocation
after a successful prefix, and leaves the request unchanged. -/
theorem try_supply_decision (self : request.Request) (key value : Usize) (entries slots : Buffer)
    (passed : Passed m prior) (width : m.bits = Usize.numBits)
    (entry : entries.At host state self.entries self.entries.len m prior)
    (slot : ∀ middle, Backed host state middle self.entries (self.entries.val.length+1) entries.capacity →
      slots.At host middle self.first key m (prior ++ entries.events self.entries.len)) :
    let history := prior ++ entries.events self.entries.len ++ slots.events key
    request.Request.try_supply host self state key value ⦃ r =>
      (r.1 = .Err .Refused ↔ ∃ bytes, ResourceFailureAt m history (.refused bytes)) ∧
      (r.1 = .Ok () ↔ Passed m history) ∧
      (∀ reason, r.1 = .Err reason → r.2.1 = self) ⦄ := by
  dsimp only
  refine spec_mono (try_supply_spec host state self key value entries slots passed width entry slot) ?_
  rintro ⟨out,next,final⟩ post
  cases out with
  | Ok u =>
    obtain ⟨_,pass,_⟩ := post
    have fit := passed_iff.mp pass
    refine ⟨iff_of_false (by simp) ?_, iff_of_true rfl pass, by simp⟩
    rintro ⟨bytes,denied⟩
    exact no_failure fit.1 fit.2 _ denied
  | Err reason =>
    obtain ⟨same,stop⟩ := post
    have failed := stop []
    simp only [List.append_nil] at failed
    refine ⟨⟨?_,?_⟩,iff_of_false (by simp) ?_,fun _ _ => same⟩
    · rintro ⟨⟩
      rcases failed with first | second
      · exact ⟨_,first⟩
      · exact ⟨_,second⟩
    · rintro ⟨bytes,denied⟩
      rcases failed with first | second
      · have eq := first.unique denied
        cases reason <;> first | rfl | cases eq
      · have eq := second.unique denied
        cases reason <;> first | rfl | cases eq
    · intro pass
      have fit := passed_iff.mp pass
      exact failed.elim (no_failure fit.1 fit.2 _) (no_failure fit.1 fit.2 _)

end Lemma.Ir.Execution
