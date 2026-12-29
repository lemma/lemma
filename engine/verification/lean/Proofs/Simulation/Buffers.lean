module
public import Proofs.Simulation.Heap
public import Proofs.Plan.CheckedSites

/-! The buffer methods of the query and of the mandatory analysis: the host's implementation of
each ends next to that of `Direct`. -/

@[expose] public section

set_option maxRecDepth 100000

simulate Lemma.eval.query.table.IdSet.try_sized
  Lemma.eval.query.table.IdSet.try_new
  Lemma.eval.query.table.IdSet.promote_loop.body
  Lemma.eval.query.table.IdSet.promote_loop
  Lemma.eval.query.table.IdSet.promote
  Lemma.eval.query.table.Parts.try_empty
  Lemma.eval.query.table.Rep.try_empty
  Lemma.eval.query.table.Record.try_empty
  Lemma.eval.query.table.IdSet.try_insert
  Lemma.math.naturals.try_normal
  Lemma.math.naturals.try_from_u64
  Lemma.plan.measures.try_wide_of
  Lemma.plan.measures.reachable_measures_loop.body
  Lemma.plan.measures.reachable_measures_loop
  Lemma.plan.measures.reachable_measures
  Lemma.math.naturals.add_shorter
  Lemma.math.naturals.try_add
  Lemma.math.naturals.try_subtract
  Lemma.plan.measures.wide_add
  Lemma.math.naturals.try_multiply
  Lemma.plan.measures.wide_mul
  Lemma.plan.measures.try_wide_dim_axpy_loop.body
  Lemma.plan.measures.try_wide_dim_axpy_loop
  Lemma.plan.measures.try_wide_dim_axpy
  Lemma.plan.measures.dim_of_step_loop.body
  Lemma.plan.measures.dim_of_step_loop
  Lemma.plan.measures.dim_of_step
  Lemma.plan.measures.dim_step_loop.body
  Lemma.plan.measures.dim_step_loop
  Lemma.plan.measures.dim_step
  Lemma.plan.measures.dimension_rounds_loop.body
  Lemma.plan.measures.dimension_rounds_loop
  Lemma.plan.measures.dimension_rounds
  Lemma.plan.measures.dimension_from
  Lemma.plan.measures.try_dim_wide
  Lemma.plan.measures.try_dim
  Lemma.eval.query.table.IdSet.try_insert_all_loop.body
  Lemma.eval.query.table.IdSet.try_insert_all_loop
  Lemma.eval.query.table.IdSet.try_insert_all
  Lemma.eval.query.table.IdSet.try_copy
  Lemma.eval.query.table.Parts.try_copy
  Lemma.eval.query.table.Rep.try_copy
  Lemma.eval.query.table.Record.try_copy_from
  Lemma.eval.query.table.Record.try_copy
  Lemma.eval.query.astep.ReadReps.try_with_followed
  Lemma.plan.types.copy_slice
  Lemma.eval.query.astep.ReadReps.try_give
  Lemma.eval.query.table.try_is_rigid_loop.body
  Lemma.eval.query.table.try_is_rigid_loop
  Lemma.eval.query.table.try_is_rigid
  Lemma.eval.query.table.Rep.try_of_outcome
  Lemma.eval.query.table.IdSet.try_union
  Lemma.eval.query.table.Parts.join
  Lemma.eval.query.table.Parts.at_top
  Lemma.eval.query.table.Rep.try_join
  Lemma.eval.query.table.Rep.try_add
  Lemma.eval.query.astep.Gathered.try_read
  Lemma.eval.query.astep.lists.try_read_places_loop.body
  Lemma.eval.query.astep.lists.try_read_places_loop
  Lemma.eval.query.astep.lists.try_read_places
  Lemma.eval.cells.try_enclosing_loop.body
  Lemma.eval.cells.try_enclosing_loop
  Lemma.eval.cells.try_enclosing
  Lemma.eval.query.graph.UnitScan.candidate_rows_loop.body
  Lemma.eval.query.graph.UnitScan.candidate_rows_loop
  Lemma.eval.query.graph.UnitScan.candidate_rows
  Lemma.eval.query.graph.UnitScan.candidate_tables_loop.body
  Lemma.eval.query.graph.UnitScan.candidate_tables_loop
  Lemma.eval.query.graph.UnitScan.candidate_tables
  Lemma.eval.query.graph.scan_units_loop.body
  Lemma.eval.query.graph.scan_units_loop
  Lemma.eval.query.graph.scan_units

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Ir.Execution Lemma.Link.PlanRoom Lemma.Proofs
open Lemma.Link Lemma

namespace Lemma.Simulation

open Lemma.eval Lemma.Link.HeapSpec

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event}

/-- The direct run returns what another run returns, which the checked run ends next to. -/
theorem Sim.through {α β : Type} [Paired M α β] [Stopping α] {x : Result α} {y z : Result β}
    (h : Sim m live prior x z) (same : ∀ d, y = ok d → z = ok d) : Sim m live prior x y :=
  fun d run => h d (same d run)

theorem copied_ok {T : Type} {r : core.result.Result T storage.Stop} {value : T}
    (run : plan.types.copied r = ok value) : r = .Ok value := by
  cases r with
  | Ok => exact congrArg _ (ok_injective run)
  | Err => simp [plan.types.copied] at run

/-- A direct call that panics at a stop returned a value. -/
macro "answered" : tactic => `(tactic| (
  rename_i run
  obtain ⟨value,first,last⟩ := (bind_eq_ok ..).mp run
  obtain ⟨⟨r,u⟩,made,rest⟩ := (bind_eq_ok ..).mp first
  cases r with
  | Ok => cases ok_injective rest; exact made.trans last
  | Err => simp at rest))

theorem unwrapped {T : Type} {call : Result (core.result.Result T storage.Stop × plan.occurrences.Direct)}
    {d} (run : Std.bind (Std.bind call (uncurry fun r _ => plan.types.copied r))
      (fun value => ok ((core.result.Result.Ok value : core.result.Result T storage.Stop),())) =
        ok d) : call = ok d := by
  obtain ⟨value,first,last⟩ := (bind_eq_ok ..).mp run
  obtain ⟨⟨r,u⟩,made,rest⟩ := (bind_eq_ok ..).mp first
  rw [made,← last,copied_ok rest]

/-- The same for a call that also returns its data. -/
theorem written {T U : Type}
    {call : Result (core.result.Result T storage.Stop × U × plan.occurrences.Direct)} {d}
    (run : Std.bind (Std.bind call (uncurry fun r => uncurry fun next _ =>
        Std.bind (plan.types.copied r) fun value => ok (value,next)))
      (uncurry fun value next => ok ((core.result.Result.Ok value :
        core.result.Result T storage.Stop),(),next)) = ok d) :
    Std.bind call (uncurry fun r => uncurry fun next u => ok (r,u,next)) = ok d := by
  obtain ⟨⟨value,next⟩,first,last⟩ := (bind_eq_ok ..).mp run
  obtain ⟨⟨r,n,u⟩,made,rest⟩ := (bind_eq_ok ..).mp first
  obtain ⟨v,same,rest⟩ := (bind_eq_ok ..).mp rest
  cases ok_injective rest
  rw [made,copied_ok same,bind_ok]
  exact last

end Lemma.Simulation

open Lemma.Simulation Lemma.Link.HeapSpec

simulate Lemma.eval.context.DimensionBuffer.measure by
  intros; exact Sim.through (T.plan.measures.try_dim (by assumption) (by assumption) _ _)
    (by intro d run; dsimp only at run; unfold Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalContextDimensionBuffer.measure Lemma.plan.measures.dim at run; answered)
simulate Lemma.eval.query.graph.UnitBuffer.dimension by
  intros; exact Sim.through (T.plan.measures.try_dim_wide (by assumption) (by assumption) _ _)
    (by intro d run; dsimp only at run; unfold Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryGraphUnitBuffer.dimension Lemma.plan.measures.dim_wide at run; answered)
simulate Lemma.eval.query.graph.UnitBuffer.exponent by
  intros; exact Sim.through (T.plan.measures.try_wide_of (by assumption) (by assumption) _)
    (by intro d run; dsimp only at run; unfold Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryGraphUnitBuffer.exponent Lemma.plan.measures.wide_of at run; answered)
simulate Lemma.eval.query.world.RecordBuffer.materialize by
  intros; exact Sim.through (T.eval.query.table.Record.try_copy_from (by assumption) _ _ (by assumption))
    (by
        intro d run
        dsimp only at run
        unfold Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryWorldRecordBuffer.materialize at run
        obtain ⟨⟨r,u⟩,made,rest⟩ := (bind_eq_ok ..).mp run
        obtain ⟨v,read,last⟩ := (bind_eq_ok ..).mp rest
        rw [made,← last,copied_ok read])
simulate Lemma.eval.query.world.RecordBuffer.duplicate by
  intros; exact Sim.through (T.eval.query.table.Record.try_copy (by assumption) _ (by assumption))
    (by intro d run; dsimp only at run; unfold Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryWorldRecordBuffer.duplicate Lemma.eval.query.table.Record.copy at run; exact unwrapped run)
simulate Lemma.eval.query.world.RecordBuffer.blank by
  intros; exact Sim.through (T.eval.query.table.Record.try_empty (by assumption) (by assumption))
    (by intro d run; dsimp only at run; unfold Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryWorldRecordBuffer.blank Lemma.eval.query.table.Record.empty at run; exact unwrapped run)
simulate Lemma.eval.query.world.RunBuffer.start_reads by
  intros; exact Sim.through (T.eval.query.astep.ReadReps.try_with_followed (by assumption) _ (by assumption))
    (by intro d run; dsimp only [Lemma.Simulation.Guarded.Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryWorldRunBuffer] at run; unfold Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryWorldRunBuffer.start_reads Lemma.eval.query.astep.ReadReps.with_followed at run; exact unwrapped run)

namespace Lemma.Simulation

open Lemma.eval Lemma.Link.HeapSpec plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} [Hosted host m live]

theorem schedule_ends (paid : Passed m prior) (here : live state prior)
    (later : query.table.IdSet) (id : Usize) :
    Sim m live prior (query.world.RecordBuffer.Blanket.schedule host state later id)
      (Std.bind (query.table.IdSet.try_insert Lemma_irEvalTableIndexBuffer later id ())
        (uncurry fun r => uncurry fun next u => ok (r,u,next))) := by
  unfold query.world.RecordBuffer.Blanket.schedule
  simulation

/-- The checked table of places adds a place as the direct table does. -/
theorem place_ends (paid : Passed m prior) (here : live state prior)
    (table : query.table.PlaceTable) (p : outcome.Place) :
    Sim m live prior (query.world.RecordBuffer.Blanket.intern_place host state table p)
      (Std.bind (query.table.PlaceTable.try_add Lemma_irEvalTableIndexBuffer
          (Lemma_irPlanTypingSlot outcome.Place) (Lemma_irPlanTypingSlot query.table.Record)
          table p ())
        (uncurry fun r => uncurry fun next u => ok (r,u,next))) := by
  unfold query.world.RecordBuffer.Blanket.intern_place query.table.PlaceTable.try_add
  simulation

theorem provide_ends (paid : Passed m prior) (here : live state prior)
    (reps : query.astep.ReadReps) (p : outcome.Place) (rep : query.table.Rep) :
    Sim m live prior (query.world.ReadBuffer.Blanket.provide host state reps p rep)
      (Std.bind (query.astep.ReadReps.try_give Lemma_irEvalTableIndexBuffer
          (Lemma_irPlanTypingSlot outcome.Place) (Lemma_irPlanTypingSlot query.table.Rep)
          reps p rep ())
        (uncurry fun r => uncurry fun next u => ok (r,u,next))) := by
  unfold query.world.ReadBuffer.Blanket.provide
  simulation

end Lemma.Simulation

simulate Lemma.eval.query.world.RecordBuffer.schedule by
  intros; exact Sim.through (schedule_ends (by assumption) (by assumption) _ _)
    (by intro d run; dsimp only at run; unfold Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryWorldRecordBuffer.schedule Lemma.eval.query.table.IdSet.insert at run; exact written run)
simulate Lemma.eval.query.world.RecordBuffer.intern_place by
  intros; exact Sim.through (place_ends (by assumption) (by assumption) _ _)
    (by intro d run; dsimp only at run; unfold Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryWorldRecordBuffer.intern_place Lemma.eval.query.table.PlaceTable.add at run; exact written run)
simulate Lemma.eval.query.world.ReadBuffer.provide by
  intros
  refine Sim.through (provide_ends (by assumption) (by assumption) _ _ _) fun d run => ?_
  dsimp only at run
  unfold Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryWorldReadBuffer.provide Lemma.eval.query.astep.ReadReps.give at run
  obtain ⟨next,first,last⟩ := (bind_eq_ok ..).mp run
  obtain ⟨⟨r,n,u⟩,made,rest⟩ := (bind_eq_ok ..).mp first
  obtain ⟨v,same,rest⟩ := (bind_eq_ok ..).mp rest
  cases ok_injective rest
  rw [made,copied_ok same,bind_ok]
  exact last
simulate Lemma.eval.steps.ApplicationBuffer.instance by simulate_method

namespace Lemma.Simulation

open Lemma.eval Lemma.Link.HeapSpec plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} [Hosted host m live]

theorem extended_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap)
    (id : Usize) (owner : Option Usize) (bind : heap.Bind) (parent : Usize) :
    Sim m live prior (h.try_extended host id owner bind parent state)
      (Std.bind (h.intern (.Frame id owner bind parent)) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) :=
  bare_ends paid here h _

/-- The checked copy of a slice is the slice. -/
theorem slice_ends {T : Type} [row : Grows host m live T] (inst : core.marker.Copy T)
    (paid : Passed m prior) (here : live state prior) (v : alloc.vec.Vec T) :
    Sim m live prior (plan.types.copy_slice inst (plan.premises.TableBuffer.Blanket T host)
        v.deref state)
      (ok ((core.result.Result.Ok v : core.result.Result (alloc.vec.Vec T) storage.Stop),())) := by
  have width : m.bits = Usize.numBits := Hosted.width host live
  obtain ⟨_,cells⟩ := row.row
  intro d run
  cases ok_injective run
  obtain ⟨next,⟨call,alive,passed⟩ | ⟨reason,call,bytes,failure⟩⟩ :=
    CopyTrace.slice (c := CopyTrace.checked m live) (state := state) (prior := prior) inst
      (CopyTrace.checked_fresh cells.fresh width) ⟨here,paid⟩ v
  · exact ⟨_,call,_,.inl ⟨passed,rfl,alive⟩⟩
  · have stop : ∃ writes, GrowthStop m (prior ++ writes) reason := by
      rcases failure with ⟨rfl,stop⟩ | ⟨rfl,stop⟩ <;> exact ⟨_,_,stop⟩
    obtain ⟨writes,stop⟩ := stop
    refine ⟨_,call,writes,Or.inr ?_⟩
    simp only [Stopping.stop,or_false]
    exact ⟨reason,rfl,stop⟩

end Lemma.Simulation

simulated Lemma.eval.heap.Heap.try_extended by Lemma.Simulation.extended_ends

simulate Lemma.eval.steps_lists.MapBuffer.bind by
  method
  unfold Lemma.eval.cells.frame_extend
  simulation
simulate Lemma.eval.query.world.RunBuffer.snapshot by
  intros
  rename_i places
  have copy := slice_ends (host := by assumption) Lemma.eval.outcome.Place.Insts.CoreMarkerCopy (by assumption) (by assumption) ⟨places⟩
  have same : alloc.vec.Vec.deref ⟨places⟩ = places := by
    apply Slice.ext
    simp [alloc.vec.Vec.val]
  rw [same] at copy
  refine Sim.through copy fun d run => ?_
  dsimp only [Lemma.Simulation.Guarded.Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryWorldRunBuffer] at run
  unfold Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryWorldRunBuffer.snapshot at run
  obtain ⟨v,first,last⟩ := (bind_eq_ok ..).mp run
  obtain ⟨w,made,same⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec
    Lemma.eval.outcome.Place.Insts.CoreCloneClone places (by intros; rfl))
  cases ok_injective (first.symm.trans made)
  subst same
  exact last

namespace Lemma.Simulation

open Lemma.eval Lemma.Link.HeapSpec plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} [Hosted host m live]

/-- A checked call next to the direct call without the way to stop. -/
theorem direct_ends {T : Type} {x : Result (core.result.Result T storage.Stop × M)}
    {call : Result (core.result.Result T storage.Stop × plan.occurrences.Direct)} {y : Result T}
    (h : Sim m live prior x call) (value : ∀ v, y = ok v → call = ok (.Ok v,())) :
    Sim m live prior x (Std.bind y fun v =>
      ok ((core.result.Result.Ok v : core.result.Result T storage.Stop),())) := by
  refine Sim.through h fun d run => ?_
  obtain ⟨v,first,last⟩ := (bind_eq_ok ..).mp run
  rw [value v first,← last]

theorem enclosing_ends (paid : Passed m prior) (here : live state prior) (h : heap.Heap)
    (frame : Usize) :
    Sim m live prior (cells.try_enclosing (plan.typing.Slot.Blanket heap.Enclosing host) h frame
        (alloc.vec.Vec.new heap.Enclosing) state)
      (Std.bind (cells.frame_enclosing h frame) fun rows =>
        ok ((core.result.Result.Ok rows : core.result.Result _ storage.Stop),())) := by
  refine direct_ends (T.eval.cells.try_enclosing paid h frame _ here) fun v run => ?_
  unfold cells.frame_enclosing at run
  obtain ⟨⟨r,u⟩,made,rest⟩ := (bind_eq_ok ..).mp run
  cases r with
  | Ok => cases ok_injective rest; exact made
  | Err => simp at rest

theorem about_ends (paid : Passed m prior) (here : live state prior) (ctx : context.Ctx)
    (h : heap.Heap) (frame : Usize) :
    Sim m live prior (outcomes.try_subject host ctx h frame state)
      (Std.bind (outcomes.subject ctx h frame) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result Usize storage.Stop),r.2,())) := by
  unfold outcomes.try_subject outcomes.subject
  refine Sim.assoc (Sim.pure fun p _ => ?_)
  obtain ⟨path,member⟩ := p
  simp only [uncurry,Std.bind_assoc]
  refine Sim.bind_checked (enclosing_ends paid here h frame) (fun history a e paid same => ?_)
    (by rintro G ⟨a,s⟩; stopped)
  obtain ⟨a,s⟩ := a
  simp only [Paired.rel] at same
  obtain ⟨rfl,here⟩ := same
  simp only [uncurry,branch_ok,bind_ok]
  exact subject_ends paid here h _ _ _

end Lemma.Simulation

simulated Lemma.eval.outcomes.try_subject by Lemma.Simulation.about_ends

namespace Lemma.Simulation

open Lemma.eval Lemma.Link.HeapSpec plan.occurrences.Direct.Insts

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
  {state : M} {prior : List Event} [Hosted host m live]

theorem raise_shape_ends (paid : Passed m prior) (here : live state prior) (ctx : context.Ctx)
    (h : heap.Heap) (frame : Usize) (t : ir.syntax.Ty) :
    Sim m live prior (outcomes.try_raise_shape host ctx h frame t state)
      (Std.bind (outcomes.raise ctx h frame (.Shape t)) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result outcome.Outcome storage.Stop),r.2,())) := by
  unfold outcomes.try_raise_shape outcomes.raise outcomes.source heap.req_draft
  simulation

theorem raise_empty_ends (paid : Passed m prior) (here : live state prior) (ctx : context.Ctx)
    (h : heap.Heap) (frame : Usize) :
    Sim m live prior (outcomes.try_raise_empty host ctx h frame state)
      (Std.bind (outcomes.raise ctx h frame .ListNotEmpty) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result outcome.Outcome storage.Stop),r.2,())) := by
  unfold outcomes.try_raise_empty outcomes.raise outcomes.source heap.req_draft
  simulation

theorem raise_present_ends (paid : Passed m prior) (here : live state prior) (ctx : context.Ctx)
    (h : heap.Heap) (frame : Usize) :
    Sim m live prior (outcomes.try_raise_present host ctx h frame state)
      (Std.bind (outcomes.raise ctx h frame .Present) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result outcome.Outcome storage.Stop),r.2,())) := by
  unfold outcomes.try_raise_present outcomes.raise outcomes.source heap.req_draft
  simulation

theorem raise_match_ends (paid : Passed m prior) (here : live state prior) (ctx : context.Ctx)
    (h : heap.Heap) (frame : Usize) (keys : alloc.vec.Vec Usize) :
    Sim m live prior (outcomes.try_raise_match host ctx h frame keys.deref state)
      (Std.bind (outcomes.raise ctx h frame (.Match keys)) fun r =>
        ok ((core.result.Result.Ok r.1 : core.result.Result outcome.Outcome storage.Stop),r.2,())) := by
  unfold outcomes.try_raise_match outcomes.raise outcomes.source heap.req_draft
  simulation

theorem leaf_ends (paid : Passed m prior) (here : live state prior)
    (g : query.astep.Gathered) (h : heap.Heap) (reads : Slice outcome.Place) (o : outcome.Outcome) :
    Sim m live prior (query.astep.SearchBuffer.Blanket.collect_leaf host state g h reads o)
      (Std.bind (query.astep.Gathered.try_add Lemma_irEvalTableIndexBuffer
          (Lemma_irPlanTypingSlot outcome.Place) g h reads o ())
        (uncurry fun r => uncurry fun next u => ok (r,u,next))) := by
  unfold query.astep.SearchBuffer.Blanket.collect_leaf query.astep.Gathered.try_add
  simulation

theorem choose_loop_ends (paid : Passed m prior) (here : live state prior)
    (v : alloc.vec.Vec outcome.Place) (v1 v2 v3 : alloc.vec.Vec Usize)
    (v4 : alloc.vec.Vec outcome.Outcome) (memo : outcome.Memo) (p : outcome.Place)
    (ws : Slice outcome.Outcome) (start i : Usize) :
    Sim m live prior (query.astep.Choices.try_open_loop (query.astep.ChoiceBuffer.Blanket host)
        (plan.typing.Slot.Blanket _ host) (plan.typing.Slot.Blanket _ host)
        (plan.typing.Slot.Blanket _ host) v v1 v2 v3 v4 memo p ws state start i)
      (query.astep.Choices.try_open_loop Lemma_irEvalQueryAstepChoiceBuffer
        (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
        v v1 v2 v3 v4 memo p ws () start i) := by
  unfold query.astep.Choices.try_open_loop query.astep.Choices.try_open_loop.body
  simulation

theorem choose_ends (paid : Passed m prior) (here : live state prior)
    (choices : query.astep.Choices) (memo : outcome.Memo) (p : outcome.Place)
    (ws : Slice outcome.Outcome) :
    Sim m live prior (query.astep.SearchBuffer.Blanket.choose_first host state choices memo p ws)
      (Std.bind (query.astep.Choices.try_open Lemma_irEvalQueryAstepChoiceBuffer
          (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
          choices memo p ws ())
        (uncurry fun r => uncurry fun next => uncurry fun memo u => ok (r,u,next,memo))) := by
  unfold query.astep.SearchBuffer.Blanket.choose_first query.astep.Choices.try_open
  simp only [Std.bind_assoc]
  refine Sim.bind (choose_loop_ends paid here _ _ _ _ _ memo p ws _ _)
    (fun history a b paid same => ?_) ?_
  · obtain ⟨r,v,v1,v2,v3,v4,memo1,s⟩ := a
    obtain ⟨r',w,w1,w2,w3,w4,memo2,u⟩ := b
    simp only [Paired.rel] at same
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,here⟩ := same
    simp only [uncurry,bind_ok]
    returned
  · rintro G ⟨r,v,v1,v2,v3,v4,memo1,s⟩; stopped

end Lemma.Simulation

simulated Lemma.eval.outcomes.try_raise_shape by Lemma.Simulation.raise_shape_ends
simulated Lemma.eval.outcomes.try_raise_empty by Lemma.Simulation.raise_empty_ends
simulated Lemma.eval.outcomes.try_raise_present by Lemma.Simulation.raise_present_ends

simulate Lemma.eval.query.astep.SupplyBuffer.shape_failure by
  method
  simp only [copy_ty_ok,bind_ok]
  simulation
simulate Lemma.eval.query.astep.WitnessBuffer.failure by simulate_method
simulate Lemma.eval.query.astep.WitnessBuffer.missing by simulate_method
simulate Lemma.eval.steps_lists.FindBuffer.no_match by
  method
  have none : Array.to_slice (Std.Array.empty Usize) = (alloc.vec.Vec.new Usize).deref := by
    apply Slice.ext
    simp [alloc.vec.Vec.deref]
    rfl
  simp only [none,Std.lift,bind_ok]
  refine Sim.bind_checked (raise_match_ends (by assumption) (by assumption) _ _ _ _)
    (fun history a e paid same => ?_) (by rintro G ⟨a,h,s⟩; stopped)
  obtain ⟨a,h,s⟩ := a
  simp only [Paired.rel] at same
  obtain ⟨rfl,rfl,here⟩ := same
  simp only [uncurry]
  returned
simulate Lemma.eval.query.astep.SearchBuffer.collect_leaf by
  intros
  refine Sim.through (leaf_ends (by assumption) (by assumption) _ _ _ _) fun d run => ?_
  dsimp only at run
  unfold Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchBuffer.collect_leaf
    Lemma.eval.query.astep.Gathered.add at run
  obtain ⟨next,first,last⟩ := (bind_eq_ok ..).mp run
  obtain ⟨⟨r,n,u⟩,made,rest⟩ := (bind_eq_ok ..).mp first
  obtain ⟨v,same,rest⟩ := (bind_eq_ok ..).mp rest
  cases ok_injective rest
  rw [made,copied_ok same,bind_ok]
  exact last
simulate Lemma.eval.query.astep.SearchBuffer.choose_first by
  intros
  refine Sim.through (choose_ends (by assumption) (by assumption) _ _ _ _) fun d run => ?_
  dsimp only at run
  unfold Lemma.plan.occurrences.Direct.Insts.Lemma_irEvalQueryAstepSearchBuffer.choose_first
    Lemma.eval.query.astep.Choices.open at run
  obtain ⟨⟨next,memo⟩,first,last⟩ := (bind_eq_ok ..).mp run
  obtain ⟨⟨r,n,k,u⟩,made,rest⟩ := (bind_eq_ok ..).mp first
  obtain ⟨v,same,rest⟩ := (bind_eq_ok ..).mp rest
  cases ok_injective rest
  rw [made,copied_ok same,bind_ok]
  exact last
