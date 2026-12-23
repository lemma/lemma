module
public import Proofs.Query.DirectChildren
public import Proofs.Query.DirectLate

public import Proofs.Query.SizeWorld
public import Proofs.Query.WalkCalls

/-! The sizes of the rules of a world of the query that read a list (`world.rs`): the elements of a
list, a pick, a body and the keys. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open plan.occurrences.Direct.Insts Lemma.Link.WorldStorage Lemma.Link.QueryTable

variable {C : Caps} {ctx : eval.context.Ctx}

theorem eval_context_Ctx_definition (c : eval.context.Ctx) (d : Usize) :
    Post (eval.context.Ctx.definition c d) fun r =>
      ∀ x, r = some x → x ∈ c.program.definitions.val := by
  unfold eval.context.Ctx.definition
  size_walk
  · rename_i x hx
    rintro y ⟨⟩
    exact List.mem_of_getElem? hx
  · simp

theorem eval_keyed_key_len {c : eval.context.Ctx} (hc : ProgCap C c) (h : eval.heap.Heap)
    (i : Usize) : Post (eval.keyed.key_len c h i) fun n => n.val ≤ C.keys := by
  unfold eval.keyed.key_len
  size_walk
  rename_i d hd
  simpa using hc.keys _ (hd _ rfl)

theorem eval_query_world_member_count {c : eval.context.Ctx} (hc : ProgCap C c) (d : Usize) :
    Post (eval.query.world.member_count c d) fun n => n.val ≤ C.members := by
  unfold eval.query.world.member_count
  size_walk
  · simp
  · rename_i d hd
    simpa using hc.members _ (hd _ rfl)

private theorem join_state (a b : eval.query.table.Rep) (m : plan.occurrences.Direct) :
    eval.query.table.Rep.try_join directIds a b m = (do
      let r ← eval.query.table.Rep.join a b
      Result.ok (.Ok r,())) := by cases m; exact join_eq a b

private theorem rule_state (w : eval.query.world.World) (p : eval.outcome.Place)
    (m : plan.occurrences.Direct) :
    w.try_rule_id Lemma_irEvalQueryWorldRecordBuffer p m = (do
      let (r,t) ← w.rule_id p
      Result.ok (r,t,())) := by cases m; exact try_rule_eq w p

private theorem insert_state (s : eval.query.table.IdSet) (id : Usize)
    (m : plan.occurrences.Direct) :
    s.try_insert directIds id m = (do
      let (b,t) ← s.insert id
      Result.ok (.Ok b, t, ())) := by cases m; exact direct_insert_id s id

theorem eval_query_world_World_force_rep {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (t : Usize) :
    Post (eval.query.world.World.force_rep Lemma_irEvalQueryWorldRecordBuffer directIds w h t ()) fun r =>
      OnStop r.1 (Full (held w h + 1)) ∧ Fit C ctx w h 1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.force_rep
  simp only [try_recall_eq, outcome_eq,
    eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
    Std.bind_assoc,uncurry,bind_ok]
  world_auto

theorem eval_query_world_World_late_rep {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (t : Usize) :
    Post (eval.query.world.World.late_rep Lemma_irEvalQueryWorldRecordBuffer directIds w h t ()) fun r =>
      OnStop r.1 (Full (held w h + 1)) ∧ Fit C ctx w h 1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.late_rep
  simp only [try_late_eq, outcome_eq,
    eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
    Std.bind_assoc,uncurry,bind_ok]
  world_auto

theorem eval_query_world_World_elements_known {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (s : eval.query.table.IdSet) (hs : s.items.val.length ≤ C.elems) :
    Post (eval.query.world.World.elements_known Lemma_irEvalQueryWorldRunBuffer w h s ()) fun r =>
      OnStop r.1 (Full (held w h + C.elems)) ∧ Fit C ctx w h C.elems r.2.1 h := by
  unfold eval.query.world.World.elements_known eval.query.world.World.elements_known_loop
  world_loop (fun (p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, m, ws, pi,
      v6, kt, v7, _, _, j) => j.val ≤ s.items.val.length ∧ Fit C ctx w h (j.val * 1)
        { ctx := { program := p, annotations := a, tables := t, request := r }, kind := k,
          table := pt, finished := v, waiting := v1, prev := v2, changed := b, later := is,
          made := v3, asked := v4, wanted := v5, runs := i, gives := i1, stack := ns, paths := p1,
          named := np, met := m, ways := ws, walk_index := pi, walks := v6, globals := kt,
          global_sets := v7 } h)
  rintro ⟨p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, m, ws, pi, v6, kt,
    v7, ⟨⟩, o, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.elements_known_loop.body]
  simp only [Lemma_irEvalQueryWorldRunBuffer.snapshot, Lemma_irPlanTypingSlot.store, rule_state,
    eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
    Std.bind_assoc,uncurry,bind_ok]
  world_auto

theorem eval_query_world_World_late_outcomes {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (s : eval.query.table.IdSet) (hs : s.items.val.length ≤ C.elems)
    (p : eval.query.table.Rep) :
    Post (eval.query.world.World.late_outcomes Lemma_irEvalQueryWorldRecordBuffer directIds w h s p ()) fun r =>
      OnStop r.1 (Full (held w h + C.elems)) ∧ Fit C ctx w h C.elems r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.late_outcomes eval.query.world.World.late_outcomes_loop
  world_loop (fun x => x.2.2.2.2.val ≤ s.items.val.length ∧
    Fit C ctx w h (x.2.2.2.2.val * 1) x.1 x.2.1)
  rintro ⟨w1, h1, p1, ⟨⟩, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.late_outcomes_loop.body]
  simp only [join_state,
    eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
    Std.bind_assoc,uncurry,bind_ok]
  world_auto

theorem eval_query_world_World_by_elements_loop {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (l : eval.query.table.IdSet) (hs : l.items.val.length ≤ C.elems)
    (p : eval.query.table.Rep) (s : eval.query.table.IdSet) :
    Post (eval.query.world.World.by_elements_loop Lemma_irEvalQueryWorldRunBuffer directIds w h l p s () 0#usize) fun r =>
      Adds C ctx w h (2 * C.elems) r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.2.1.items.val.length ≤ s.items.val.length + (2 * C.elems) := by
  unfold eval.query.world.World.by_elements_loop
  world_loop (fun x => x.2.2.2.2.2.val ≤ l.items.val.length ∧
    Fit C ctx w h (x.2.2.2.2.2.val * 2) x.1 x.2.1 ∧
    x.2.2.2.1.items.val.length ≤ s.items.val.length + (x.2.2.2.2.2.val * 2))
  rintro ⟨w1, h1, p1, s1, ⟨⟩, j⟩ ⟨hj, hf, hr⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.by_elements_loop.body]
  simp only [rule_state, join_state, insert_state,
    eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
    Std.bind_assoc,uncurry,bind_ok]
  world_auto

theorem eval_query_world_World_by_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (l : eval.query.table.Record) (hs : l.elems.items.val.length ≤ C.elems)
    (p : eval.query.table.Rep) (s : eval.query.table.IdSet) :
    Post (eval.query.world.World.by_elements Lemma_irEvalQueryWorldRunBuffer directIds w h l p s ()) fun r =>
      Adds C ctx w h (3 * C.elems) r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.2.1.items.val.length ≤ s.items.val.length + (3 * C.elems) := by
  unfold eval.query.world.World.by_elements
  world_auto

theorem Link_WorldStorage_directOperand {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) :
    Post (Lemma.Link.WorldStorage.directOperand w p) fun r =>
      Adds C ctx w h 1 r.1 r.2 h ∧
        OnOk r.1 fun o => OnSome o fun x => RepCap C h.cells.val x.2.2 := by
  rw [Lemma.Link.WorldStorage.operand_eq]
  world_auto

theorem eval_query_world_World_element_rules {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (o : eval.query.table.Rep)
    (s : eval.query.table.IdSet) :
    Post (eval.query.world.World.element_rules Lemma_irEvalQueryWorldRunBuffer directIds w h p o s ()) fun r =>
      Adds C ctx w h (3 * C.elems + 1) r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.2.1.items.val.length ≤ s.items.val.length + (3 * C.elems + 1) := by
  unfold eval.query.world.World.element_rules
  simp only [direct_empty_parts, join_state, try_recall_eq,
    eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
    Std.bind_assoc,uncurry,bind_ok]
  world_auto

theorem eval_query_world_World_pick_rules {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (o : eval.query.table.Rep)
    (s : eval.query.table.IdSet) :
    Post (eval.query.world.World.pick_rules Lemma_irEvalQueryWorldRunBuffer directIds w h p o s ()) fun r =>
      Adds C ctx w h (3 * C.elems + 1) r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.2.1.items.val.length ≤ s.items.val.length + (3 * C.elems + 1) := by
  unfold eval.query.world.World.pick_rules
  simp only [direct_empty_parts, join_state, try_recall_eq,
    eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
    Std.bind_assoc,uncurry,bind_ok]
  world_auto

set_option maxHeartbeats 400000 in
theorem eval_query_world_World_body_rules {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (o : eval.query.table.Rep)
    (s : eval.query.table.IdSet) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.body_rules Lemma_irEvalQueryWorldRecordBuffer directIds Lemma_irEvalSteps_listsMapBuffer
      w h p o s e ()) fun r =>
      Adds C ctx w h 7 r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.2.1.items.val.length ≤ s.items.val.length + 7 := by
  unfold eval.query.world.World.body_rules
  simp only [try_recall_eq,try_insert_eq,Lemma_irEvalSteps_listsMapBuffer.bind,
    Lemma_irEvalStepsListBuffer.pending,direct_insert_id,join_eq,direct_empty_parts,
    eval.query.astep.lists.allocated,core.result.Result.Insts.CoreOpsTry.branch,
    Std.bind_assoc,uncurry,bind_ok]
  world_auto

private theorem insert_place_state (w : eval.query.world.World) (p : eval.outcome.Place)
    (s : eval.query.table.IdSet) (m : plan.occurrences.Direct) :
    w.try_insert_id Lemma_irEvalQueryWorldRecordBuffer p s m = (do
      let (r,t,u) ← Lemma.Link.WorldStorage.directInsert w p s
      Result.ok (r,t,u,())) := by cases m; exact try_insert_eq w p s

theorem eval_query_world_World_try_forced_insts {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (t : Usize) :
    Post (eval.query.world.World.try_forced_insts Lemma_irEvalQueryWorldRecordBuffer
      (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _) w h t ()) fun r =>
      OnStop r.1 (Full (held w h + 1)) ∧ OnOk r.1 (fun v => v.val.length ≤ C.insts + 1) ∧
        Fit C ctx w h 1 r.2.1 h := by
  refine post_iff.mpr ?_
  rintro ⟨r,u,⟨⟩⟩ run
  have actual : Lemma.Link.WorldStorage.directForced w h t = Result.ok (r,u,h) := by
    simp [Lemma.Link.WorldStorage.directForced,run,uncurry]
  exact post_iff.mp (Link_WorldStorage_directForced hw t) _ actual

theorem eval_query_world_World_key_places {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (i : Usize) (s : eval.query.table.IdSet) :
    Post (eval.query.world.World.key_places Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalCellsFrameBuffer
      w h i s ()) fun r =>
      Adds C ctx w h (2 * C.keys) r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.1.items.val.length ≤ s.items.val.length + (2 * C.keys) := by
  have loop : ∀ n : Usize, n.val ≤ C.keys →
      Post (eval.query.world.World.key_places_loop Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalCellsFrameBuffer
      w h i s () w.ctx.program w.ctx.annotations
        w.ctx.tables w.ctx.request n 0#usize) fun r =>
          Adds C ctx w h (2 * C.keys) r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.1.items.val.length ≤ s.items.val.length + (2 * C.keys) := by
    intro n hn
    unfold eval.query.world.World.key_places_loop
    world_loop (fun x => x.2.2.2.2.val ≤ n.val ∧ Fit C ctx w h (x.2.2.2.2.val * 2) x.1 x.2.1 ∧
    x.2.2.1.items.val.length ≤ s.items.val.length + (x.2.2.2.2.val * 2))
    rintro ⟨w1, h1, s1, ⟨⟩, j⟩ ⟨hj, hf, hr⟩
    have hw1 := hf.caps
    simp only [eval.query.world.World.key_places_loop.body,eval.keyed.try_key_place,
      Lemma_irEvalCellsFrameBuffer.frame,insert_place_state,eval.query.astep.lists.allocated,
      core.result.Result.Insts.CoreOpsTry.branch,Std.bind_assoc,uncurry,bind_ok]
    world_auto
  unfold eval.query.world.World.key_places
  refine post_bind (eval_keyed_key_len hw.cap h i) fun n hn => ?_
  exact loop n hn

theorem eval_query_world_World_pending_read {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (t : Usize) (s : eval.query.table.IdSet) :
    Post (eval.query.world.World.pending_read Lemma_irEvalQueryWorldRecordBuffer
      w h t s ()) fun r =>
      Adds C ctx w h 1 r.1 r.2.1 h ∧
        r.2.2.1.items.val.length ≤ s.items.val.length + 1 := by
  unfold eval.query.world.World.pending_read
  simp only [try_insert_eq]
  world_auto

/-- What the key places of the instances that an element forces to add. -/
def keyReads (C : Caps) : Nat := (C.insts + 1) * (2 * C.keys)

theorem eval_query_world_World_key_reads_loop {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (s : eval.query.table.IdSet)
    (fs : alloc.vec.Vec (Usize × Option eval.outcome.Place)) (hj : fs.val.length ≤ C.insts + 1) :
    Post (eval.query.world.World.key_reads_loop Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalCellsFrameBuffer
      w h s () fs 0#usize) fun r =>
      Adds C ctx w h (keyReads C) r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.1.items.val.length ≤ s.items.val.length + (keyReads C) := by
  unfold eval.query.world.World.key_reads_loop keyReads
  world_loop (fun x => x.2.2.2.2.val ≤ fs.val.length ∧
    Fit C ctx w h (x.2.2.2.2.val * (2 * C.keys)) x.1 x.2.1 ∧
    x.2.2.1.items.val.length ≤ s.items.val.length + (x.2.2.2.2.val * (2 * C.keys)))
  rintro ⟨w1, h1, a1, ⟨⟩, j⟩ ⟨hj, hf, hr⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.key_reads_loop.body]
  world_auto

theorem eval_query_world_World_key_reads {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (t : Usize) (s : eval.query.table.IdSet) :
    Post (eval.query.world.World.key_reads Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalCellsFrameBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      w h t s ()) fun r =>
      Adds C ctx w h (keyReads C + 2) r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.1.items.val.length ≤ s.items.val.length + (keyReads C + 2) := by
  unfold eval.query.world.World.key_reads
  world_auto

/-- What the reads of the keys of the elements of a list add. -/
def keyRules (C : Caps) : Nat := C.elems * (keyReads C + 2)

theorem eval_query_world_World_key_rules_loop0 {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (s e : eval.query.table.IdSet) (hj : e.items.val.length ≤ C.elems) :
    Post (eval.query.world.World.key_rules_loop0 Lemma_irEvalQueryWorldRunBuffer Lemma_irEvalCellsFrameBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      w h s () e 0#usize) fun r =>
      Adds C ctx w h (keyRules C) r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.1.items.val.length ≤ s.items.val.length + (keyRules C) := by
  unfold eval.query.world.World.key_rules_loop0 keyRules
  world_loop (fun x => x.2.2.2.2.val ≤ e.items.val.length ∧
    Fit C ctx w h (x.2.2.2.2.val * (keyReads C + 2)) x.1 x.2.1 ∧
    x.2.2.1.items.val.length ≤ s.items.val.length + (x.2.2.2.2.val * (keyReads C + 2)))
  rintro ⟨w1, h1, a1, ⟨⟩, j⟩ ⟨hj, hf, hr⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.key_rules_loop0.body]
  world_auto

theorem eval_query_world_World_key_rules_loop1 {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (s e : eval.query.table.IdSet) (hj : e.items.val.length ≤ C.elems) :
    Post (eval.query.world.World.key_rules_loop1 Lemma_irEvalQueryWorldRunBuffer Lemma_irEvalCellsFrameBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      w h s () e 0#usize) fun r =>
      Adds C ctx w h (keyRules C) r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.1.items.val.length ≤ s.items.val.length + (keyRules C) := by
  unfold eval.query.world.World.key_rules_loop1 keyRules
  world_loop (fun x => x.2.2.2.2.val ≤ e.items.val.length ∧
    Fit C ctx w h (x.2.2.2.2.val * (keyReads C + 2)) x.1 x.2.1 ∧
    x.2.2.1.items.val.length ≤ s.items.val.length + (x.2.2.2.2.val * (keyReads C + 2)))
  rintro ⟨w1, h1, a1, ⟨⟩, j⟩ ⟨hj, hf, hr⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.key_rules_loop1.body]
  world_auto

theorem eval_query_world_World_key_rules {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (s : eval.query.table.IdSet) :
    Post (eval.query.world.World.key_rules Lemma_irEvalQueryWorldRunBuffer Lemma_irEvalCellsFrameBuffer (Lemma_irPlanTypingSlot _) (Lemma_irPlanTypingSlot _)
      w h p s ()) fun r =>
      Adds C ctx w h (keyRules C + C.elems + 1) r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.1.items.val.length ≤ s.items.val.length + (keyRules C + C.elems + 1) := by
  unfold eval.query.world.World.key_rules
  simp only [try_recall_eq,core.result.Result.Insts.CoreOpsTry.branch,
    Std.bind_assoc,uncurry,bind_ok]
  world_auto

end Lemma.Size
