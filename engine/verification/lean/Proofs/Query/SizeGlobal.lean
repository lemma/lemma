module
public import Proofs.Query.SizeWalkInputs
public import Proofs.Query.DirectInputs
public import Proofs.Query.RuleTry

public import Proofs.Query.SizeWalk

/-! The sizes of one step of the global walk of the query (`world.rs`): the children and the own
places of an instance. -/

@[expose] public section

open Lemma.plan.occurrences.Direct.Insts
open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

variable {C : Caps} {ctx : eval.context.Ctx}

theorem eval_query_world_World_site_sizes {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (i d : Usize) (us : Slice (Usize × Usize × Usize))
    (s : eval.query.table.IdSet) :
    Post (eval.query.world.World.site_sizes Lemma_irEvalQueryWorldRoundBuffer w h i d us s ()) fun r =>
      Adds C ctx w h (us.val.length * 2) r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.1.items.val.length ≤ s.items.val.length + us.val.length * 2 := by
  unfold eval.query.world.World.site_sizes eval.query.world.World.site_sizes_loop
  world_loop (fun x => x.2.2.2.2.val ≤ us.val.length ∧
    Fit C ctx w h (x.2.2.2.2.val * 2) x.1 x.2.1 ∧
    x.2.2.1.items.val.length ≤ s.items.val.length + x.2.2.2.2.val * 2)
  rintro ⟨w1, h1, s1, ⟨⟩, j⟩ ⟨hj, hf, hr⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.site_sizes_loop.body]
  simp only [Lemma.Link.WorldStorage.try_size_eq,
    Std.bind_assoc,
    uncurry,
    bind_ok]
  world_auto

/-- What the applications of an instance add. -/
def globalApps (C : Caps) : Nat := C.apps * (C.insts + 4)

theorem eval_query_world_World_global_apps {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (d : Usize) (s : eval.query.world.Reached) (leads : Slice Bool) :
    Post (eval.query.world.World.global_apps Lemma_irEvalQueryWorldRoundBuffer w h d s leads (alloc.vec.Vec.new _) ()) fun r =>
      Adds C ctx w h (globalApps C) r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.1.val.length ≤ globalApps C := by
  have ha := hw.cap.apps
  unfold eval.query.world.World.global_apps eval.query.world.World.global_apps_loop globalApps
  generalize w.ctx.tables.application_of.entries = es at ha ⊢
  refine post_loop (fun x => x.2.2.2.2.val ≤ es.val.length ∧
    Fit C ctx w h (x.2.2.2.2.val * (C.insts + 4)) x.1 x.2.1 ∧
    x.2.2.1.val.length ≤ 0 + x.2.2.2.2.val * (C.insts + 4)) ⟨by simp, .refl hw _, by simp⟩ ?_
  rintro ⟨w1, h1, o, ⟨⟩, j⟩ ⟨hj, hf, ho⟩
  have hw1 := hf.caps
  have hb : j.val * (C.insts + 4) ≤ C.apps * (C.insts + 4) := Nat.mul_le_mul_right _ (hj.trans ha)
  simp only [eval.query.world.World.global_apps_loop.body]
  simp only [Lemma.Link.WorldStorage.try_app_eq,
    Lemma.Size.direct_push_reached,
    Std.bind_assoc,
    uncurry,
    bind_ok,
    eval.query.astep.lists.allocated,
    Lemma.Link.QueryWorld.branch_ok']
  world_auto

theorem eval_query_world_World_lead_rows {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (i l : Usize) (p : eval.outcome.Place) (s : eval.query.table.IdSet) :
    Post (eval.query.world.World.lead_rows Lemma_irEvalQueryWorldRoundBuffer w h i l p s ()) fun r =>
      Adds C ctx w h (rowChildren C + 6) r.1 r.2.1 r.2.2.1 ∧
        (OnOk r.1 fun v => v.val.length ≤ rowChildren C) ∧
        r.2.2.2.1.items.val.length ≤ s.items.val.length + 1 := by
  unfold eval.query.world.World.lead_rows
  simp only [Lemma.Link.WorldStorage.try_insert_eq,
    Lemma.Link.QueryTable.direct_new_ids,
    Lemma.Link.WorldStorage.try_row_eq,
    Std.bind_assoc,
    uncurry,
    bind_ok,
    eval.query.astep.lists.allocated,
    Lemma.Link.QueryWorld.branch_ok']
  world_auto

theorem eval_query_world_World_first_rows {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (i l : Usize) (b : Bool) (s : eval.query.table.IdSet) :
    Post (eval.query.world.World.first_rows Lemma_irEvalQueryWorldRoundBuffer w h i l b s ()) fun r =>
      Adds C ctx w h (rowChildren C + 8) r.1 r.2.1 r.2.2.1 ∧
        (OnOk r.1 fun v => v.val.length ≤ rowChildren C) ∧
        r.2.2.2.1.items.val.length ≤ s.items.val.length + 1 := by
  unfold eval.query.world.World.first_rows
  simp only [Lemma.Size.direct_rows_place,
    Std.bind_assoc,
    uncurry,
    bind_ok,
    eval.query.astep.lists.allocated,
    Lemma.Link.QueryWorld.branch_ok']
  world_auto

theorem eval_query_world_World_global_rows {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (i m : Usize) (leads : Slice Bool) (s : eval.query.table.IdSet) :
    Post (eval.query.world.World.global_rows Lemma_irEvalQueryWorldRoundBuffer w h i m leads s ()) fun r =>
      Adds C ctx w h (rowChildren C + 8) r.1 r.2.1 r.2.2.1 ∧
        (OnOk r.1 fun v => v.val.length ≤ rowChildren C) ∧
        r.2.2.2.1.items.val.length ≤ s.items.val.length + 1 := by
  unfold eval.query.world.World.global_rows
  world_auto

/-- What the rows of the members of an instance add. -/
def globalRows (C : Caps) : Nat := C.members * (rowChildren C + 8)

private theorem append_direct (a : alloc.vec.Vec eval.query.world.Reached)
    (b : Slice eval.query.world.Reached) (host : plan.occurrences.Direct) :
    eval.query.world.try_push_reached Lemma.Link.QueryTable.directIds (Lemma_irPlanTypingSlot _) a b host = (do
      let v ← Lemma.Link.WorldStorage.directPush a b
      Result.ok (.Ok (),v,())) := by
  cases host
  exact direct_push_reached a b

private theorem empty_direct (host : plan.occurrences.Direct) :
    eval.query.table.IdSet.try_new Lemma.Link.QueryTable.directIds host = (do
      let s ← eval.query.table.IdSet.new
      Result.ok (.Ok s, ())) := by
  cases host
  exact Lemma.Link.QueryTable.direct_new_ids

theorem eval_query_world_World_global_member_rows {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (i d : Usize) (leads : Slice Bool) (s : eval.query.table.IdSet) :
    Post (eval.query.world.World.global_member_rows Lemma_irEvalQueryWorldRoundBuffer w h i d leads s ()) fun r =>
      Adds C ctx w h (globalRows C) r.1 r.2.1 r.2.2.1 ∧
        (OnOk r.1 fun v => v.val.length ≤ globalRows C) ∧
        r.2.2.2.1.items.val.length ≤ s.items.val.length + globalRows C := by
  unfold eval.query.world.World.global_member_rows globalRows
  refine post_bind (eval_query_world_member_count hw.cap d) fun n hn => ?_
  unfold eval.query.world.World.global_member_rows_loop
  refine post_loop (fun x => x.2.2.2.2.2.val ≤ n.val ∧
    Fit C ctx w h (x.2.2.2.2.2.val * (rowChildren C + 8)) x.1 x.2.1 ∧
    x.2.2.1.items.val.length ≤ s.items.val.length + x.2.2.2.2.2.val * (rowChildren C + 8) ∧
    x.2.2.2.2.1.val.length ≤ 0 + x.2.2.2.2.2.val * (rowChildren C + 8))
    ⟨by simp, .refl hw _, by simp, by simp⟩ ?_
  rintro ⟨w1, h1, s1, ⟨⟩, o, j⟩ ⟨hj, hf, hr, ho⟩
  have hw1 := hf.caps
  have hb : j.val * (rowChildren C + 8) ≤ C.members * (rowChildren C + 8) :=
    Nat.mul_le_mul_right _ (hj.trans hn)
  simp only [eval.query.world.World.global_member_rows_loop.body]
  simp only [append_direct,
    Std.bind_assoc,
    uncurry,
    bind_ok,
    eval.query.astep.lists.allocated,
    Lemma.Link.QueryWorld.branch_ok']
  world_auto

/-- What one step of a global walk for `n` units adds. -/
def globalChildren (C : Caps) (n : Nat) : Nat := n * 2 + globalApps C + globalRows C

theorem eval_query_world_World_try_global_children {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (i : Usize) (us : Slice (Usize × Usize × Usize)) (leads : Slice Bool)
    (s : eval.query.table.IdSet) :
    Post (eval.query.world.World.try_global_children Lemma_irEvalQueryWorldRoundBuffer w h i us leads s ()) fun r =>
      Adds C ctx w h (globalChildren C us.val.length) r.1 r.2.1 r.2.2.1 ∧
        (OnOk r.1 fun v => v.val.length ≤ globalApps C + globalRows C) ∧
        r.2.2.2.1.items.val.length ≤ s.items.val.length + globalChildren C us.val.length := by
  unfold eval.query.world.World.try_global_children globalChildren
  simp only [empty_direct,append_direct,
    Std.bind_assoc,
    uncurry,
    bind_ok,
    eval.query.astep.lists.allocated,
    Lemma.Link.QueryWorld.branch_ok']
  world_auto

end Lemma.Size
