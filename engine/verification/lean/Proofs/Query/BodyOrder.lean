module
public import Proofs.Query.AndOrChecked
public import Proofs.Query.SearchResumeWrites

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom QueryTable QueryLists QuerySearch eval.query.astep
open Lemma.Ir.AbsStep Lemma.Ir.RecordJoin

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {state : M} {prior : List Event} {place : Usize} {nodes : List ir.program.Node}
    {h : heap.Heap} {rr : ReadReps} {qs πs : List Place} {R : Place → ARec}
    {ps : Slice outcome.Place}

/-- The checked scan suspends on the same first miss and queues the same remaining
    places in the same order. No allocation is needed for the first miss. -/
theorem SlotsAt.body_order (slots : SlotsAt outcome.Place host m live place)
    (width : m.bits = Usize.numBits) (here : live state prior) (paid : Passed m prior)
    (hn : WfExprs nodes) (hw : WfHeap nodes h) (read : ReadRepsRep nodes h rr qs R)
    (hp : List.Forall₂ (PlaceRep nodes h) ps.val πs) (more : alloc.vec.Vec outcome.Place)
    (room : more.val.length + πs.length ≤ Usize.max)
    (layout : (more.val.length + πs.length) * place.val < 2 ^ (m.bits - 1)) :
    try_need_in_order (plan.typing.Slot.Blanket outcome.Place host) rr ps more state ⦃ r =>
      ∃ xs, Addressable m.bits xs ∧
        ((live r.2.2 (prior ++ xs) ∧ Passed m (prior ++ xs) ∧
          directNeed rr ps more = ok (r.1,r.2.1)) ∨
        ∃ reason, r.1 = .Err (.Stop reason) ∧ GrowthStop m (prior ++ xs) reason) ⦄ := by
  refine spec_mono (slots.ordered width here paid hn hw read hp more room layout) ?_
  rintro ⟨r,dst,t⟩ ⟨xs,ax,run⟩
  refine ⟨_,ax,?_⟩
  rcases run with ⟨active,grants,miss,rep,need,stop,_,full,empty,shape⟩ | ⟨reason,eq,halt,_⟩
  · obtain ⟨⟨d,out⟩,call,other,rep',need',stop',_,full',empty',shape'⟩ :=
      spec_imp_exists (need_in_order_spec hn hw read hp more room)
    dsimp only at *
    cases same_operands hn hw rep rep'
    have eq : dst = out := by
      apply alloc.vec.Vec.ext
      exact shape.trans shape'.symm
    subst out
    refine .inl ⟨active,grants,?_⟩
    rw [call]
    suffices d = r by rw [this]
    cases r with
    | Err reason =>
      cases reason with
      | Stop s => exact (stop s rfl).elim
      | Need p => exact (need' p).mpr ((need p).mp rfl)
    | Ok val =>
      cases d with
      | Err reason =>
        cases reason with
        | Stop s => exact (stop' s rfl).elim
        | Need p => cases (need p).mpr ((need' p).mp rfl)
      | Ok ans =>
        cases val <;> cases ans
        · rfl
        · obtain ⟨π,hπ,_,bad⟩ := empty rfl
          cases bad.symm.trans (full' rfl π hπ).2
        · obtain ⟨π,hπ,_,bad⟩ := empty' rfl
          cases bad.symm.trans (full rfl π hπ).2
        · rfl
  · exact .inr ⟨reason,eq,halt⟩

end Lemma.Ir.Execution
