module
public import Proofs.Simulation.Generate
public import Proofs.Plan.SlotStorage

/-! The functions that ask the host themselves, next to the direct functions that they stand for. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir.Execution Lemma.Link.PlanRoom Lemma.Proofs
open Lemma.Link Lemma

namespace Lemma.Simulation

open Lemma.eval

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} {T : Type} [Hosted host m live]

theorem append_ends [Grows host m live T] (paid : Passed m prior)
    (here : live state prior) (v : alloc.vec.Vec T) (x : T) :
    Sim m live prior (storage.append host state v x)
      (Std.bind (v.push x) fun v1 =>
        ok ((core.result.Result.Ok v.len : core.result.Result Usize storage.Stop),(),v1)) := by
  unfold storage.append storage.append_for
  change Sim m live prior (Std.bind (storage.reserve_index host state v v.len) _) _
  simulation

end Lemma.Simulation

simulated Lemma.eval.storage.append by Lemma.Simulation.append_ends
simulate Lemma.plan.typing.Slot.store by simulate_method
simulate Lemma.plan.premises.TableBuffer.fresh by simulate_method
simulate Lemma.plan.reports.MeasureBuffer.term by simulate_method
simulate Lemma.plan.reports.MeasureBuffer.word by simulate_method
simulate Lemma.eval.paths.PathBuffer.ascend by simulate_method

namespace Lemma.Simulation

open Lemma.eval

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} [Hosted host m live]

/-- The slots that the checked code clears are those that the direct code makes. -/
theorem cleared (count : Usize) : storage.clear_slots (alloc.vec.Vec.new Usize) count =
    alloc.vec.from_elem core.clone.CloneUsize 0#usize count := by
  obtain ⟨a,left,_,zeros⟩ := spec_imp_exists (PlanRoom.clear_slots count)
  obtain ⟨b,right,made⟩ := spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneUsize 0#usize count (by simp))
  rw [left,right]
  have same : a = b := alloc.vec.Vec.ext _ _ (zeros.trans made.1.symm)
  rw [same]

theorem table_new_ends (paid : Passed m prior) (here : live state prior) :
    Sim m live prior (table.KeyTable.try_new host state)
      (Std.bind table.KeyTable.new fun t =>
        ok ((core.result.Result.Ok t : core.result.Result table.KeyTable storage.Stop),())) := by
  unfold table.KeyTable.try_new table.KeyTable.new
  rw [← cleared]
  simulation

theorem table_insert_ends (paid : Passed m prior) (here : live state prior) (t : table.KeyTable)
    (key : Usize × Usize × Usize) (value : Usize) :
    Sim m live prior (table.KeyTable.try_insert host t key value state)
      (Std.bind (t.insert key value) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Bool storage.Stop),r.2,())) := by
  unfold table.KeyTable.try_insert table.KeyTable.insert
  refine Sim.assoc (Sim.pure fun o _ => ?_)
  cases o with
  | some => simp only [core.option.Option.is_some,core.option.Option.is_none,Option.isSome_some,Option.isNone_some,Bool.false_eq_true,ite_true,ite_false,bind_ok]; returned
  | none =>
  simp only [core.option.Option.is_some,core.option.Option.is_none,Option.isSome_none,Option.isNone_none,Bool.false_eq_true,ite_true,ite_false,Std.bind_assoc,
    table.KeyTable.grow,← cleared]
  simulation

theorem memo_capacity_ends (paid : Passed m prior) (here : live state prior) (count : Usize) :
    Sim m live prior (outcome.Memo.try_with_capacity host count state)
      (Std.bind (outcome.Memo.with_capacity count) fun t =>
        ok ((core.result.Result.Ok t : core.result.Result outcome.Memo storage.Stop),())) := by
  unfold outcome.Memo.try_with_capacity outcome.Memo.with_capacity
  simp only [← cleared,Std.bind_assoc,alloc.vec.Vec.with_capacity]
  simulation

theorem memo_push_ends (paid : Passed m prior) (here : live state prior) (t : outcome.Memo)
    (entry : outcome.Entry) :
    Sim m live prior (outcome.Memo.try_push host t entry state)
      (Std.bind (t.push entry) fun r =>
        ok ((core.result.Result.Ok () : core.result.Result Unit storage.Stop),r,())) := by
  unfold outcome.Memo.try_push outcome.Memo.push
  simp only [Std.bind_assoc,outcome.Memo.grow,← cleared]
  simulation

theorem id_push_ends (paid : Passed m prior) (here : live state prior) (t : stacks.IdStack)
    (x : Usize) :
    Sim m live prior (stacks.IdStack.try_push host t state x)
      (Std.bind (t.push x) fun r =>
        ok ((core.result.Result.Ok () : core.result.Result Unit storage.Stop),r,())) := by
  unfold stacks.IdStack.try_push
  simulation
  intro full d run
  obtain ⟨_,push,_⟩ := (HeapSpec.bind_eq_ok ..).mp run
  unfold stacks.IdStack.push at push
  obtain ⟨_,_,rest⟩ := (HeapSpec.bind_eq_ok ..).mp push
  obtain ⟨j,next,_⟩ := (HeapSpec.bind_eq_ok ..).mp rest
  exact next_full full j next

end Lemma.Simulation

simulated Lemma.eval.table.KeyTable.try_new by Lemma.Simulation.table_new_ends
simulated Lemma.eval.table.KeyTable.try_insert by Lemma.Simulation.table_insert_ends
simulated Lemma.eval.outcome.Memo.try_with_capacity by Lemma.Simulation.memo_capacity_ends
simulated Lemma.eval.outcome.Memo.try_push by Lemma.Simulation.memo_push_ends
simulated Lemma.eval.stacks.IdStack.try_push by Lemma.Simulation.id_push_ends

simulate Lemma.eval.context.SearchBuffer.push by simulate_method
simulate Lemma.eval.table.IndexBuffer.index by simulate_method
simulate Lemma.eval.table.IndexBuffer.remember by simulate_method
simulate Lemma.eval.stacks.VisitBuffer.begin_memo by simulate_method
simulate Lemma.eval.stacks.VisitBuffer.publish by simulate_method
simulate Lemma.eval.query.astep.ChoiceBuffer.publish by simulate_method
simulate Lemma.eval.query.astep.ChoiceBuffer.begin by simulate_method

namespace Lemma.Simulation

open Lemma.eval plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} [Hosted host m live]

theorem register_ends (paid : Passed m prior) (here : live state prior) (index : paths.PathIndex)
    (path value : Usize) :
    Sim m live prior (paths.PathBuffer.Blanket.register host state index path value)
      (Std.bind (index.insert path 0#usize value) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Bool storage.Stop),(),r.2)) := by
  obtain ⟨table⟩ := index
  unfold paths.PathBuffer.Blanket.register paths.PathIndex.insert
  cases table with
  | none =>
    simp only [core.option.Option.is_none,Option.isNone_none,ite_true,Std.bind_assoc,bind_ok]
    simulation
  | some t =>
    simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false,bind_ok,
      Std.bind_assoc]
    simulation

end Lemma.Simulation

simulated Lemma.eval.paths.PathBuffer.Blanket.register by Lemma.Simulation.register_ends
simulate Lemma.eval.paths.PathBuffer.register by
  intros; exact Lemma.Simulation.register_ends (by assumption) (by assumption) _ _ _
simulate Lemma.eval.paths.PathBuffer.remember by
  simulate_method
  intro last d run
  obtain ⟨_,_,rest⟩ := (Lemma.Link.HeapSpec.bind_eq_ok ..).mp run
  obtain ⟨_,push,_⟩ := (Lemma.Link.HeapSpec.bind_eq_ok ..).mp rest
  exact Lemma.Simulation.push_full (by simpa using last) _ _ push

namespace Lemma.Simulation

open Lemma.eval

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} [Hosted host m live]

theorem extend_places_ends (paid : Passed m prior) (here : live state prior)
    (row : alloc.vec.Vec outcome.Place) (more : Slice outcome.Place) :
    Sim m live prior (query.world.RunBuffer.Blanket.extend_places host state row more)
      (Std.bind (alloc.vec.Vec.extend_from_slice outcome.Place.Insts.CoreCloneClone row more)
        fun v => ok ((core.result.Result.Ok () : core.result.Result Unit storage.Stop),(),v)) := by
  unfold query.world.RunBuffer.Blanket.extend_places
  have sum := Usize.checked_add_bv_spec row.len more.len
  simp only [lift,bind_ok]
  cases eq : row.len.checked_add more.len with
  | some n => simulation
  | none =>
    rw [eq] at sum
    intro d run
    obtain ⟨_,call,_⟩ := (HeapSpec.bind_eq_ok ..).mp run
    unfold alloc.vec.Vec.extend_from_slice at call
    rw [dite_eq_right (by simp at sum ⊢; scalar_tac)] at call
    simp at call

end Lemma.Simulation

simulate Lemma.eval.query.world.RunBuffer.extend_places by
  intros; exact Lemma.Simulation.extend_places_ends (by assumption) (by assumption) _ _
