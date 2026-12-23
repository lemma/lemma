module
public import Proofs.Query.DirectChildren
public import Proofs.Query.WalkCalls

public import Proofs.Query.SizeWalkInputs

/-! The sizes of the walk along a path and of the units that a value names (`world.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open plan.occurrences.Direct.Insts Lemma.Link.WorldStorage Lemma.Link.QueryTable

variable {C : Caps} {ctx : eval.context.Ctx}

/-- What the rows of the elements of a list add. -/
def rowChildren (C : Caps) : Nat := C.elems * (C.insts + 2)

set_option maxHeartbeats 800000 in
theorem eval_query_world_try_row_children_loop {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (i : Usize) (is : eval.query.table.IdSet) (k : Option Usize)
    (r : eval.query.table.Record) (hr : r.elems.items.val.length ≤ C.elems) (lid key : Usize) :
    Post (eval.query.world.try_row_children_loop
      Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      w h i is k () (alloc.vec.Vec.new _) r lid key none
      0#usize) fun r =>
      Adds C ctx w h (rowChildren C) r.1 r.2.1 r.2.2.1 ∧
        OnOk r.1 fun v => v.val.length ≤ rowChildren C := by
  unfold eval.query.world.try_row_children_loop rowChildren
  refine post_loop (fun x => x.2.2.2.2.2.val ≤ r.elems.items.val.length ∧
    Fit C ctx w h (x.2.2.2.2.2.val * (C.insts + 2)) x.1 x.2.1 ∧
    x.2.2.2.1.val.length ≤ 0 + x.2.2.2.2.2.val * (C.insts + 2) ∧
    OnSome x.2.2.2.2.1 fun q => StopOf q (Full (held w h + C.elems * (C.insts + 2))))
    ⟨by simp, .refl hw _, by simp, onSome_none.mpr trivial⟩ ?_
  rintro ⟨w1, h1, ⟨⟩, o, nd, j⟩ ⟨hj, hf, ho, hn⟩
  have hw1 := hf.caps
  have hb : j.val * (C.insts + 2) ≤ C.elems * (C.insts + 2) := Nat.mul_le_mul_right _ (hj.trans hr)
  simp only [eval.query.world.try_row_children_loop.body]
  world_auto

theorem Link_WorldStorage_directRows {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (s : eval.query.world.Reached) (l : Usize) (k : Option Usize) :
    Post (Lemma.Link.WorldStorage.directRows w h s l k) fun r =>
      Adds C ctx w h (rowChildren C + 5) r.1 r.2.1 r.2.2 ∧
        OnOk r.1 fun v => v.val.length ≤ rowChildren C := by
  unfold Lemma.Link.WorldStorage.directRows eval.query.world.try_row_children
  simp only [direct_rows_place,try_recall_eq,try_rule_eq,Lemma_irEvalStepsApplicationBuffer.extend,eval.query.astep.lists.allocated,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

theorem eval_query_world_World_state_of {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (k : Usize) (s : Slice eval.query.world.Reached) :
    Post (eval.query.world.World.state_of
      Lemma_irEvalTableIndexBuffer (Lemma_irPlanTypingSlot _)
      w k s ()) fun r => Adds C ctx w h 1 r.1 r.2.1 h := by
  unfold eval.query.world.World.state_of
  simp only [direct_new_ids,direct_insert_id,try_copy_eq,
    eval.query.astep.lists.allocated,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

theorem eval_query_world_World_app_step {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (k n : Usize) :
    Post (eval.query.world.World.app_step
      Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      w h k n ()) fun r => Adds C ctx w h 5 r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.app_step
  simp only [direct_new_ids,try_app_eq,
    eval.query.astep.lists.allocated,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

private theorem resumed_new (u : plan.occurrences.Direct) :
    eval.query.table.IdSet.try_new Lemma_irEvalTableIndexBuffer u = (do
      let s ← eval.query.table.IdSet.new
      Result.ok (.Ok s,())) := by
  cases u
  exact direct_new_ids

private theorem resumed_insert (s : eval.query.table.IdSet) (id : Usize)
    (u : plan.occurrences.Direct) :
    eval.query.table.IdSet.try_insert Lemma_irEvalTableIndexBuffer s id u = (do
      let (b,t) ← s.insert id
      Result.ok (.Ok b,t,())) := by
  cases u
  exact direct_insert_id s id

set_option maxHeartbeats 800000 in
theorem eval_query_world_World_row_step {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (k l j : Usize) :
    Post (eval.query.world.World.row_step
      Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      w h k l j ()) fun r =>
      Adds C ctx w h (rowChildren C + 10) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.row_step
  simp only [direct_rows_place,resumed_new,try_row_eq,try_insert_eq,resumed_insert,
    eval.query.astep.lists.allocated,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

theorem eval_query_world_World_no_instances (w : eval.query.world.World) (k : Usize) :
    Post (eval.query.world.World.no_instances w k) fun _ => True := by
  unfold eval.query.world.World.no_instances
  size_auto

theorem eval_query_world_World_walk_step {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (k p : Usize) (s : eval.heap.Seg) :
    Post (eval.query.world.World.walk_step
      Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      w h k p s ()) fun r =>
      Adds C ctx w h (rowChildren C + 10) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.walk_step
  world_auto

/-- What the walk along a path that a value names adds. -/
def walkSteps (C : Caps) : Nat := C.path * (rowChildren C + 10)

theorem eval_query_world_try_walk_loop0 {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (k : Usize) (steps : alloc.vec.Vec (Usize × Usize × eval.heap.Seg))
    (hs : steps.val.length ≤ C.path) (n : Usize) (hn : n.val = steps.val.length) :
    Post (eval.query.world.try_walk_loop0
      Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer
      Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) Lemma_irEvalPathsPathBuffer
      w.ctx.program w.ctx.annotations w.ctx.tables
      w.ctx.request w.kind w.table w.finished w.waiting w.prev w.changed w.later w.made w.asked
      w.wanted w.runs w.gives w.stack w.paths w.named w.met w.ways w.walk_index w.walks w.globals
      w.global_sets h () k steps n) fun r => Adds C ctx w h (walkSteps C) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.try_walk_loop0 walkSteps
  refine post_loop (fun (p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, m, ws,
      pi, v6, kt, v7, h1, _, _, j) => ∃ c, c + j.val = steps.val.length ∧
        Fit C ctx w h (c * (rowChildren C + 10))
        { ctx := { program := p, annotations := a, tables := t, request := r }, kind := k,
          table := pt, finished := v, waiting := v1, prev := v2, changed := b, later := is,
          made := v3, asked := v4, wanted := v5, runs := i, gives := i1, stack := ns, paths := p1,
          named := np, met := m, ways := ws, walk_index := pi, walks := v6, globals := kt,
          global_sets := v7 } h1) ⟨0, by omega, .refl hw _⟩ ?_
  rintro ⟨p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, m, ws, pi, v6, kt,
    v7, h1, ⟨⟩, _, j⟩ ⟨c, hj, hf⟩
  have hw1 := hf.caps
  have hb : c * (rowChildren C + 10) ≤ C.path * (rowChildren C + 10) :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [eval.query.world.try_walk_loop0.body,
    Lemma_irEvalPathsPathBuffer.register,Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,
    bind_ok,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  size_walk
  all_goals try (refine ⟨c + 1, by scalar_tac, ?_⟩)
  all_goals size_end

theorem Link_WorldStorage_directWalk {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : Usize) (hp : PathIn h.cells.val C.path p.val) :
    Post (Link.WorldStorage.directWalk w h p) fun r =>
      Adds C ctx w h (walkSteps C + 1) r.1 r.2.1 r.2.2 := by
  unfold Link.WorldStorage.directWalk
  refine post_bind (P := fun r => Adds C ctx w h (walkSteps C + 1) r.1 r.2.1 r.2.2.1) ?_ ?_
  case refine_2 =>
    rintro ⟨r,t,g,⟨⟩⟩ hh
    exact post_ok.mpr hh
  unfold eval.query.world.try_walk
  simp only [Lemma_irEvalStepsApplicationBuffer.instance,Lemma_irEvalPathsPathBuffer.register,
    Lemma_irPlanTypingSlot.store,Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated,
    core.result.Result.Insts.CoreOpsTry.branch]
  size_walk
  all_goals try (rename_i bad; obtain ⟨_,e,-⟩ := bad; solve | cases e)
  all_goals
    first
    | rename_i host res val hval
      refine post_iff.mpr ?_
      rintro ⟨r,w1,h1,u⟩ call
      dsimp only
      obtain ⟨pair,e,hbound⟩ := hval
      cases e
      cases host
      first
      | have post := post_iff.mp (eval_query_world_try_walk_loop0 hw val.1 val.2 hbound
          val.2.len (by simp)) (r,w1,h1,u) call
        simp only [Adds] at post
        obtain ⟨stop,fit⟩ := post
        cases fit
        size_end
      | rename_i root heap hg hs _ index _ walks hwalk
        have post := post_iff.mp (eval_query_world_try_walk_loop0
          (w := { w with walk_index := index, walks := walks })
          (hw.carry rfl rfl rfl rfl hg) val.1 val.2 hbound val.2.len (by simp)) (r,w1,h1,u) call
        simp only [Adds,held] at post
        obtain ⟨stop,fit⟩ := post
        cases fit
        size_end
    | size_end

theorem Link_WorldStorage_directSize {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (i e : Usize) (s : eval.query.table.IdSet) :
    Post (Lemma.Link.WorldStorage.directSize w h i e s) fun r =>
      Adds C ctx w h 2 r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.items.val.length ≤ s.items.val.length + 2 := by
  unfold Lemma.Link.WorldStorage.directSize eval.query.world.World.try_size_read
  simp only [plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer.frame,
    Link.WorldStorage.try_insert_eq,Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

theorem Link_WorldStorage_directUnit {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p m u : Usize) (hp : PathIn h.cells.val C.path p.val) :
    Post (Link.WorldStorage.directUnit w h p m u) fun r =>
      Adds C ctx w h (walkSteps C + 4) r.1 r.2.1 r.2.2 := by
  unfold Link.WorldStorage.directUnit
  refine post_bind (P := fun r => Adds C ctx w h (walkSteps C + 4) r.1 r.2.1 r.2.2.1) ?_ ?_
  case refine_2 =>
    rintro ⟨r,t,g,⟨⟩⟩ hh
    exact post_ok.mpr hh
  unfold eval.query.world.World.try_unit_reads_of
  simp only [Link.WorldStorage.try_walk_eq,Link.WorldStorage.try_size_eq,
    Link.QueryTable.direct_new_ids,Link.QueryTable.direct_insert_id,Std.bind_assoc,
    uncurry,bind_ok,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

/-- What the ways of the units that a value names add. -/
def unitWays (C : Caps) : Nat := C.units * (walkSteps C + 4)

theorem Link_WorldStorage_directUnitWays {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (fs : Slice (Usize × Usize × Usize)) (hl : fs.val.length ≤ C.units)
    (hp : ∀ f ∈ fs.val, PathIn h.cells.val C.path f.1.val) :
    Post (Link.WorldStorage.directUnitWays w h fs) fun r =>
      Adds C ctx w h (unitWays C) r.1 r.2.1 r.2.2 ∧
        OnOk r.1 fun s => s.items.val.length ≤ C.units := by
  unfold Link.WorldStorage.directUnitWays eval.query.world.World.try_unit_ways
  simp only [direct_new_ids,Std.bind_assoc,uncurry,bind_ok,
    eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  unfold unitWays
  refine post_bind eval_query_table_IdSet_new fun s hs => ?_
  refine post_bind (P := fun r => Adds C ctx w h (C.units * (walkSteps C + 4)) r.1 r.2.1 r.2.2.1 ∧
    OnOk r.1 fun s => s.items.val.length ≤ C.units) ?_ ?_
  case refine_2 =>
    rintro ⟨r,t,g,⟨⟩⟩ hh
    exact post_ok.mpr hh
  unfold eval.query.world.World.try_unit_ways_loop
  refine post_loop (fun x => x.2.2.2.2.val ≤ fs.val.length ∧
    Fit C ctx w h (x.2.2.2.2.val * (walkSteps C + 4)) x.1 x.2.1 ∧
    x.2.2.2.1.items.val.length ≤ x.2.2.2.2.val)
    ⟨by simp, .refl hw _, by simp [hs]⟩ ?_
  rintro ⟨w1, h1, ⟨⟩, o, j⟩ ⟨hj, hf, ho⟩
  have hw1 := hf.caps
  have hg := hf.cells
  have hb : j.val * (walkSteps C + 4) ≤ C.units * (walkSteps C + 4) :=
    Nat.mul_le_mul_right _ (hj.trans hl)
  have hp1 : ∀ f, fs.val[j.val]? = some f → PathIn h1.cells.val C.path f.1.val :=
    fun f hf => (hp f (List.mem_of_getElem? hf)).mono hg
  simp only [eval.query.world.World.try_unit_ways_loop.body,try_unit_eq,direct_insert_id,
    Std.bind_assoc,uncurry,bind_ok,eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch]
  size_walk
  all_goals try exact hp1 _ (by assumption)
  all_goals size_end

end Lemma.Size
