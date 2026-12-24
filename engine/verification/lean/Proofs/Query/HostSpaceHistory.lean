module
public import Proofs.Query.HostSpaceVector

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval Lemma.Size QueryLists

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}

    {state next : M} {prior : List Event} {h out : heap.Heap} {p : outcome.Place}
    {es : Slice Usize} {result : outcome.Stepped}

/-- A cost witness alone cannot determine a host transition. Even for
    the same successful list call, both an empty bound and the price of
    reserving the list are admissible collection costs. -/
theorem StepAction.list_histories (Φ : Frame)
    (call : steps.try_step_list (steps.ListBuffer.Blanket host) h p es state =
      ok (.Ok result,out,next))
    (retained : ∀ s xs t π n writes, live s xs → StepAction host m s xs t π n writes none →
      Passed m (xs ++ writes) → live t (xs ++ writes))
    (here : live state prior) (paid : Passed m prior)
    {stride : Nat} (small : stride ≤ 8) (positive : 0 < es.val.length)
    (room : es.val.length * stride < 2 ^ (m.bits - 1))
    (grant : m.grants prior (es.val.length * stride) = true) :
    live next prior ∧ live next (prior ++ [.allocate (es.val.length * stride)]) := by
  let xs := List.replicate es.val.length (Expr.boolean true)
  let π : Place := ⟨Φ,.list xs .boolean⟩
  have action : ∀ writes, Collection (h.cells.val.length + xs.length) xs.length 8 writes →
      StepAction host m state prior next π h.cells.val.length writes none :=
    fun _ cost => .list (by simp [xs]) cost call
  have charge : freshEvents xs.length stride = [.allocate (es.val.length * stride)] := by
    simp [freshEvents,xs,Nat.ne_of_gt positive]
  have first := retained _ _ _ _ _ _ here (action [] .empty) (by simpa using paid)
  rw [List.append_nil] at first
  refine ⟨first,retained _ _ _ _ _ _ here (action _ ?_) (paid.push ?_)⟩
  · rw [← charge]
    exact .start small
  · simp [Event.check,room,grant]

/-- Therefore the old resumption premise would rule out a state that
    remembers precisely which allocations have been granted. -/
theorem StepAction.list_not_exact (Φ : Frame)
    (call : steps.try_step_list (steps.ListBuffer.Blanket host) h p es state =
      ok (.Ok result,out,next))
    (unique : ∀ {s xs ys}, live s xs → live s ys → xs = ys)
    (here : live state prior) (paid : Passed m prior)
    {stride : Nat} (small : stride ≤ 8) (positive : 0 < es.val.length)
    (room : es.val.length * stride < 2 ^ (m.bits - 1))
    (grant : m.grants prior (es.val.length * stride) = true) :
    ¬ (∀ s xs t π n writes, live s xs → StepAction host m s xs t π n writes none →
      Passed m (xs ++ writes) → live t (xs ++ writes)) := by
  intro retained
  obtain ⟨empty,full⟩ := list_histories Φ call retained here paid small positive room grant
  have conflict := congrArg List.length (unique empty full)
  simp at conflict

end Lemma.Ir.Execution
