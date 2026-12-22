module
public import Proofs.Machine.Know
public import Proofs.Machine.Follow

/-! A path search carries one host through root creation, the walk to the
nearest resolved ancestor, frame creation and insertion of each new row.
A stopped computation returns the heap at the point of refusal. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Ir Lemma.Link.HeapSpec Lemma.Link.PathsSpec
open eval.paths eval.heap eval.cells eval.steps

abbrev foundSlot := plan.occurrences.Direct.Insts.Lemma_irPlanTypingSlot Found
abbrev foundInstances := plan.occurrences.Direct.Insts.Lemma_irEvalStepsApplicationBuffer

structure FindStorage {S : Type} (paths : PathBuffer S) (slot : plan.typing.Slot S Found)
    (instances : ApplicationBuffer S) (frames : FrameBuffer S) (limit : Nat)
    (live : S → Prop) (stopped : S → eval.storage.Stop → Prop) : Prop where
  cache : ∀ {s}, live s → ∃ p : PathModel paths (limit + 1), KnownModel p slot ∧ p.live s ∧
    (∀ t, p.live t → live t) ∧ (∀ t reason, p.stopped t reason → stopped t reason)
  frame : ∀ {s}, live s → ∀ (heap : Heap) inst owner f out,
    heap.cells.val.length + 2 ≤ Usize.max → heap.cells.val.length ≤ limit →
    make_frame heap inst owner = ok (f,out) →
    ∃ t, (frames.frame s heap inst owner = ok (.Ok f,t,out) ∧ live t) ∨
      ∃ reason, frames.frame s heap inst owner = ok (.Err reason,t,heap) ∧ stopped t reason
  root : ∀ {s}, live s → ∀ (heap : Heap) (d : Usize) id out,
    heap.cells.val.length + 2 ≤ Usize.max → heap.cells.val.length ≤ limit →
    heap.args.val.length ≤ heap.cells.val.length →
    make_instance heap d 0#usize (alloc.vec.Vec.new _) = ok (id,out) →
    ∃ t, (instances.instance s heap d 0#usize (alloc.vec.Vec.new _) = ok (.Ok id,t,out) ∧ live t) ∨
      ∃ reason, instances.instance s heap d 0#usize (alloc.vec.Vec.new _) =
        ok (.Err reason,t,heap) ∧ stopped t reason

theorem directFind (limit : Nat) :
    FindStorage plainPaths foundSlot foundInstances directFrames limit (fun _ => True) (fun _ _ => False) where
  cache := by
    intro state active
    exact ⟨directPathsAt _,directIndex _ _,trivial,fun _ _ => trivial,fun _ _ h => h⟩
  frame := by
    intro state _ h i owner f out _ _ made
    refine ⟨(),.inl ⟨?_,trivial⟩⟩
    simp [plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer.frame,made,uncurry]
  root := by
    intro state _ h d id out _ _ _ made
    refine ⟨(),.inl ⟨?_,trivial⟩⟩
    simp [plan.occurrences.Direct.Insts.Lemma_irEvalStepsApplicationBuffer.instance,made,uncurry]

variable {S : Type} {paths : PathBuffer S} {slot : plan.typing.Slot S Found}
    {instances : ApplicationBuffer S} {frames : FrameBuffer S} {limit : Nat}
    {live : S → Prop} {stopped : S → eval.storage.Stop → Prop} {state : S}
    {ctx : eval.context.Ctx} {heap out : Heap} {memo : eval.outcome.Memo}

/-- The state left by a successful cache write is available to the next
segment. Either reservation can fail, including a resize of the index. -/
theorem FindStorage.insert (b : FindStorage paths slot instances frames limit live stopped)
    (here : live state) {ix : PathIndex} {qs : List Usize} (keys : IxRep ix qs)
    {v : alloc.vec.Vec Found} (len : qs.length = v.val.length)
    (few : v.val.length ≤ limit) (room : v.val.length < Usize.max)
    {p n : Usize} {yes : Bool} {dst : PathIndex} {next : Found} {after : alloc.vec.Vec Found}
    (ins : ix.insert p 0#usize n = ok (yes,dst)) (push : v.push next = ok after) :
    (∃ s t, paths.register state ix p n = ok (.Ok yes,s,dst) ∧
      slot.store s v next = ok (.Ok (),t,after) ∧ live t) ∨
    (∃ reason s held, paths.register state ix p n = ok (.Err reason,s,held) ∧ stopped s reason) ∨
    ∃ reason s t held, paths.register state ix p n = ok (.Ok yes,s,dst) ∧
      slot.store s v next = ok (.Err reason,t,held) ∧ stopped t reason := by
  obtain ⟨model,index,active,grant,refusal⟩ := b.cache here
  obtain ⟨⟨decision,s,held⟩,call,post⟩ := s1_spec_exists
    (index.register _ _ _ _ _ _ _ active keys (by omega) ins)
  cases decision with
  | Err reason => exact .inr (.inl ⟨reason,s,held,call,refusal s reason post⟩)
  | Ok added =>
    obtain ⟨alive,rfl,rfl⟩ := post
    obtain ⟨⟨result,t,kept⟩,store,done⟩ := s1_spec_exists
      (index.store _ _ _ _ alive room (by omega) push)
    cases result with
    | Err reason => exact .inr (.inr ⟨reason,s,t,kept,call,store,refusal t reason done⟩)
    | Ok receipt =>
      obtain ⟨good,rfl⟩ := done
      exact .inl ⟨s,t,call,store,grant t good⟩

end Lemma.Machine
