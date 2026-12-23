module
public import Proofs.Query.DirectChildren

public import Proofs.Query.SizeElements
public import Proofs.Query.WalkCalls

/-! Input paths, forced instances and row reads during a walk (`world.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

open plan.occurrences.Direct.Insts Lemma.Link.WorldStorage Lemma.Link.QueryTable

variable {C : Caps} {ctx : eval.context.Ctx}

theorem eval_paths_ascend_to_known (h : eval.heap.Heap) (index : eval.paths.PathIndex) (o p : Usize)
    {n : Nat} (hp : PathIn h.cells.val n p.val) :
    Post (eval.paths.ascend_to_known Lemma_irEvalPathsPathBuffer h index o p ())
      fun r => ∃ pair, r.1 = .Ok pair ∧ pair.2.val.length ≤ n := by
  have loop : ∀ found, Post (eval.paths.ascend_to_known_loop
      plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer (.Ok found) h index o ()
      (alloc.vec.Vec.new _) p) fun r => r.2.1.val.length ≤ n ∧ ∃ x, r.2.2 = .Ok x := by
    intro found
    unfold eval.paths.ascend_to_known_loop
    refine post_loop (fun x => (∃ o, x.1 = .Ok o) ∧ ∃ m, PathIn h.cells.val m x.2.2.2.val ∧ x.2.2.1.val.length + m ≤ n)
      ⟨⟨_,rfl⟩,n, hp, by simp⟩ ?_
    rintro ⟨found, host, above, current⟩ ⟨⟨o1,rfl⟩,m, h1, h2⟩
    simp only [eval.paths.ascend_to_known_loop.body,
      plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer.ascend]
    size_walk
    · rename_i hc _ _ _ _
      cases h1 with
      | nil h => rw [h] at hc; cases hc
      | push h hb =>
        rw [h] at hc
        cases hc
        exact ⟨⟨_,rfl⟩, _, hb, by size_arith⟩
    exact ⟨by size_arith,_,rfl⟩
  unfold eval.paths.ascend_to_known
  refine post_bind_eq fun found _ => ?_
  refine post_bind (loop found) ?_
  rintro ⟨s,v,found1⟩ ⟨hv,answer,rfl⟩
  simp only at hv
  cases answer <;> simp [uncurry, core.result.Result.Insts.CoreOpsTry.branch,post_ok,post_fail]
  exact hv

theorem eval_paths_known_above (h : eval.heap.Heap) (index : eval.paths.PathIndex) (o p : Usize)
    {n : Nat} (hp : PathIn h.cells.val n p.val) :
    Post (eval.paths.known_above h index o p) fun r => r.2.val.length ≤ n := by
  unfold eval.paths.known_above
  refine post_bind (eval_paths_ascend_to_known h index o p hp) ?_
  rintro ⟨decision,s⟩ ⟨pair,rfl,post⟩
  exact post_ok.mpr post

theorem try_push_reached_direct (a : alloc.vec.Vec eval.query.world.Reached)
    (b : Slice eval.query.world.Reached) :
    Post (eval.query.world.try_push_reached Lemma.Link.QueryTable.directIds (Lemma_irPlanTypingSlot _) a b ())
      fun r => r.1 = .Ok () ∧ r.2.1.val.length ≤ a.val.length + b.val.length := by
  unfold eval.query.world.try_push_reached eval.query.world.try_push_reached_loop
  refine post_loop (fun x => x.2.2.val ≤ b.val.length ∧ x.1.val.length ≤ a.val.length + x.2.2.val)
    ⟨by simp, by simp⟩ ?_
  rintro ⟨v, ⟨⟩, i⟩ ⟨h1, h2⟩
  simp only [eval.query.world.try_push_reached_loop.body,try_copy_eq,Lemma_irPlanTypingSlot.store,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  size_auto

theorem direct_push_reached (a : alloc.vec.Vec eval.query.world.Reached)
    (b : Slice eval.query.world.Reached) :
    eval.query.world.try_push_reached Lemma.Link.QueryTable.directIds (Lemma_irPlanTypingSlot _) a b () = (do
      let v ← directPush a b
      Result.ok (.Ok (),v,())) := by
  have success := try_push_reached_direct a b
  unfold directPush
  cases eq : eval.query.world.try_push_reached Lemma.Link.QueryTable.directIds
      (Lemma_irPlanTypingSlot _) a b () with
  | ret x =>
    rw [eq] at success
    obtain ⟨r,v,⟨⟩⟩ := x
    have hr : r = .Ok () := (post_ok.mp success).1
    subst r
    simp [uncurry,plan.types.copied]
  | div => simp
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp

theorem Link_WorldStorage_directPush (a : alloc.vec.Vec eval.query.world.Reached)
    (b : Slice eval.query.world.Reached) :
    Post (directPush a b) fun r => r.val.length ≤ a.val.length + b.val.length := by
  unfold directPush
  refine post_bind (try_push_reached_direct a b) ?_
  rintro ⟨r,v,⟨⟩⟩ ⟨-,hv⟩
  exact post_bind (post_true _) fun _ _ => post_ok.mpr hv

theorem eval_query_world_World_try_rows_read (w : eval.query.world.World) (h : eval.heap.Heap)
    (i l e : Usize) :
    Post (eval.query.world.World.try_rows_read
      Lemma_irEvalStepsApplicationBuffer
      w h i l e ()) fun r => Grew h 1 r.2.1 ∧ ∃ x, r.1 = .Ok x := by
  unfold eval.query.world.World.try_rows_read
  simp only [Lemma_irEvalStepsApplicationBuffer.extend,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  size_auto
  all_goals exact ⟨_,rfl⟩

theorem eval_query_world_World_try_rows_place (w : eval.query.world.World) (h : eval.heap.Heap)
    (i l : Usize) :
    Post (eval.query.world.World.try_rows_place
      Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer
      w h i l ()) fun r => Grew h 2 r.2.1 ∧ ∃ x, r.1 = .Ok x := by
  unfold eval.query.world.World.try_rows_place
  simp only [Lemma_irEvalCellsFrameBuffer.frame,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  size_walk
  all_goals try (obtain ⟨x,rfl⟩ := (show ∃ x, _ = (core.result.Result.Ok x : core.result.Result Bool eval.storage.Stop) from by assumption))
  all_goals size_auto
  all_goals exact ⟨_,rfl⟩

theorem Link_WorldStorage_directRowsPlace (w : eval.query.world.World) (h : eval.heap.Heap)
    (i l : Usize) :
    Post (Lemma.Link.WorldStorage.directRowsPlace w h i l) fun r => Grew h 2 r.2 := by
  unfold Lemma.Link.WorldStorage.directRowsPlace
  size_auto

theorem direct_rows_place (w : eval.query.world.World) (h : eval.heap.Heap) (i l : Usize) :
    eval.query.world.World.try_rows_place Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer w h i l () = (do
      let (p,u) ← Lemma.Link.WorldStorage.directRowsPlace w h i l
      Result.ok (.Ok p,u,())) := by
  have ok := eval_query_world_World_try_rows_place w h i l
  unfold Lemma.Link.WorldStorage.directRowsPlace
  cases eq : eval.query.world.World.try_rows_place Lemma_irEvalStepsApplicationBuffer
      Lemma_irEvalCellsFrameBuffer w h i l () with
  | ret a =>
    rw [eq] at ok
    obtain ⟨r,u,⟨⟩⟩ := a
    obtain ⟨-,p,hp⟩ := post_ok.mp ok
    change r = .Ok p at hp
    subst r
    simp [uncurry,plan.types.copied]
  | div => simp
  | vis e k =>
    cases e with
    | fail err =>
      have hk : k = PEmpty.elim := funext (fun z => nomatch z)
      subst hk
      rw [← Result.fail_eq_vis]
      simp

theorem eval_query_world_World_rows_given (w : eval.query.world.World) (h : eval.heap.Heap)
    (p : eval.outcome.Place) :
    Post (eval.query.world.World.rows_given Lemma_irEvalStepsApplicationBuffer w h p ()) fun r =>
      Grew h 1 r.2.1 ∧ ∃ b, r.1 = .Ok b := by
  unfold eval.query.world.World.rows_given
  simp only [Lemma_irEvalStepsApplicationBuffer.extend,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  size_auto
  all_goals exact ⟨_,rfl⟩

theorem eval_query_world_matching_applications (h : eval.heap.Heap)
    (s : eval.query.world.Reached) (path : Usize) (js : Slice Usize) (pid : Usize) :
    Post (eval.query.world.matching_applications Lemma_irEvalTableIndexBuffer
        (Lemma_irPlanTypingSlot _) h s path js pid (alloc.vec.Vec.new _) ())
      fun r => r.1 = .Ok () ∧ r.2.1.val.length ≤ js.val.length := by
  unfold eval.query.world.matching_applications eval.query.world.matching_applications_loop
  refine post_loop (fun x => x.1.val.length ≤ x.2.2.val ∧ x.2.2.val ≤ js.val.length)
    ⟨by simp, by simp⟩ ?_
  rintro ⟨v, ⟨⟩, k⟩ ⟨h1,h2⟩
  simp only [eval.query.world.matching_applications_loop.body,try_copy_eq,direct_insert_id,
    Lemma_irPlanTypingSlot.store,eval.query.astep.lists.allocated,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

theorem Link_WorldStorage_directApps {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (s : eval.query.world.Reached) (n : Usize) :
    Post (Lemma.Link.WorldStorage.directApps w h s n) fun r =>
      Adds C ctx w h 4 r.1 r.2.1 r.2.2 ∧ OnOk r.1 fun v => v.val.length ≤ C.insts := by
  unfold Lemma.Link.WorldStorage.directApps eval.query.world.try_app_children
  simp only [Lemma_irEvalCellsFrameBuffer.frame,Lemma_irEvalStepsApplicationBuffer.extend,
    direct_instances,try_recall_eq,try_rule_eq,eval.query.astep.lists.allocated,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  size_walk
  all_goals size_end

theorem eval_query_world_World_rows_of_element {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (s : eval.query.world.Reached) (at' : eval.query.world.RowsAt)
    (fs : Slice (Usize × Option eval.outcome.Place))
    (out : alloc.vec.Vec eval.query.world.Reached) :
    Post (eval.query.world.World.rows_of_element
      Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer (Lemma_irPlanTypingSlot _)
      w h s at' fs out ()) fun r =>
      Adds C ctx w h fs.val.length r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.1.val.length ≤ out.val.length + fs.val.length := by
  have loop : Post (eval.query.world.World.rows_of_element_loop
      Lemma_irEvalQueryWorldRecordBuffer Lemma_irEvalTableIndexBuffer (Lemma_irPlanTypingSlot _)
      w h s at' fs out () 0#usize) fun r =>
      Adds C ctx w h fs.val.length r.1 r.2.1 h ∧
        r.2.2.1.val.length ≤ out.val.length + fs.val.length := by
    unfold eval.query.world.World.rows_of_element_loop
    world_loop (fun x => x.2.2.2.val ≤ fs.val.length ∧ Fit C ctx w h (x.2.2.2.val * 1) x.1 h ∧
      x.2.1.val.length ≤ out.val.length + x.2.2.2.val * 1)
    rintro ⟨w1, o, ⟨⟩, j⟩ ⟨hj, hf, ho⟩
    have hw1 := hf.caps
    simp only [eval.query.world.World.rows_of_element_loop.body,try_copy_eq,direct_insert_id,
    try_insert_eq,Lemma_irPlanTypingSlot.store,eval.query.astep.lists.allocated,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    world_auto
  unfold eval.query.world.World.rows_of_element
  refine post_bind loop fun r hr => ?_
  exact post_ok.mpr hr

end Lemma.Size
