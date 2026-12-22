module

public import Proofs.Query.SizeElements

/-! The sizes of the walk along a path and of the units that a value names (`world.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

variable {C : Caps} {ctx : eval.context.Ctx}

theorem eval_paths_known_above (h : eval.heap.Heap) (index : eval.paths.PathIndex) (o p : Usize)
    {n : Nat} (hp : PathIn h.cells.val n p.val) :
    Post (eval.paths.known_above h index o p) fun r => r.2.val.length ≤ n := by
  have loop : ∀ found, Post (eval.paths.ascend_to_known_loop
      plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer found h index o ()
      (alloc.vec.Vec.new _) p) fun r => r.2.1.val.length ≤ n := by
    intro found
    unfold eval.paths.ascend_to_known_loop
    refine post_loop (fun x => ∃ m, PathIn h.cells.val m x.2.2.2.val ∧ x.2.2.1.val.length + m ≤ n)
      ⟨n, hp, by simp⟩ ?_
    rintro ⟨found, host, above, current⟩ ⟨m, h1, h2⟩
    simp only [eval.paths.ascend_to_known_loop.body,
      plan.occurrences.Direct.Insts.Lemma_irEvalPathsPathBuffer.ascend]
    size_walk
    · rename_i hc _ _ _ _
      cases h1 with
      | nil h => rw [h] at hc; cases hc
      | push h hb =>
        rw [h] at hc
        cases hc
        exact ⟨_, hb, by size_arith⟩
    all_goals size_arith
  unfold eval.paths.known_above eval.paths.ascend_to_known
  refine post_bind (P := fun r => match r.1 with
    | .Err _ => True
    | .Ok pair => pair.2.val.length ≤ n) ?_ ?_
  · refine post_bind_eq fun found _ => ?_
    refine post_bind (loop (.Ok found)) ?_
    rintro ⟨s,v,found1⟩ hv
    simp only at hv
    rcases found1 with (_ | k) | reason <;>
      simp [uncurry, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, post_ok, post_fail, hv]
  · rintro ⟨decision,s⟩ post
    cases decision with
    | Err => exact post_fail
    | Ok => exact post_ok.mpr post

theorem eval_query_world_push_reached (a : alloc.vec.Vec eval.query.world.Reached)
    (b : Slice eval.query.world.Reached) :
    Post (eval.query.world.push_reached a b) fun r =>
      r.val.length ≤ a.val.length + b.val.length := by
  unfold eval.query.world.push_reached eval.query.world.push_reached_loop
  refine post_loop (fun x => x.2.val ≤ b.val.length ∧ x.1.val.length ≤ a.val.length + x.2.val)
    ⟨by simp, by simp⟩ ?_
  rintro ⟨v, i⟩ ⟨h1, h2⟩
  simp only [eval.query.world.push_reached_loop.body]
  size_auto

theorem eval_query_world_World_rows_read (w : eval.query.world.World) (h : eval.heap.Heap)
    (i l e : Usize) :
    Post (eval.query.world.World.rows_read w h i l e) fun r => Grew h 1 r.2 := by
  unfold eval.query.world.World.rows_read
  size_auto

theorem eval_query_world_World_rows_place (w : eval.query.world.World) (h : eval.heap.Heap)
    (i l : Usize) :
    Post (eval.query.world.World.rows_place w h i l) fun r => Grew h 2 r.2 := by
  unfold eval.query.world.World.rows_place
  size_auto

theorem eval_query_world_World_rows_given (w : eval.query.world.World) (h : eval.heap.Heap)
    (p : eval.outcome.Place) :
    Post (eval.query.world.World.rows_given w h p) fun r => Grew h 1 r.2 := by
  unfold eval.query.world.World.rows_given
  size_auto

theorem eval_query_world_World_app_children_loop (w : eval.query.world.World) (h : eval.heap.Heap)
    (is : eval.query.table.IdSet) (path : Usize) (js : alloc.vec.Vec Usize) (pid : Usize) :
    Post (eval.query.world.World.app_children_loop w h is (alloc.vec.Vec.new _) path js pid 0#usize)
      fun (p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, m, ws, pi, v6, kt, v7,
        out) =>
        ({ ctx := { program := p, annotations := a, tables := t, request := r }, kind := k,
           table := pt, finished := v, waiting := v1, prev := v2, changed := b, later := is,
           made := v3, asked := v4, wanted := v5, runs := i, gives := i1, stack := ns, paths := p1,
           named := np, met := m, ways := ws, walk_index := pi, walks := v6, globals := kt,
           global_sets := v7 } : eval.query.world.World) = w ∧
          out.val.length ≤ js.val.length := by
  unfold eval.query.world.World.app_children_loop
  refine post_loop (fun x => x.1.val.length ≤ x.2.val ∧ x.2.val ≤ js.val.length)
    ⟨by simp, by simp⟩ ?_
  rintro ⟨v, k⟩ ⟨h1, h2⟩
  simp only [eval.query.world.World.app_children_loop.body]
  world_auto

theorem eval_query_world_World_app_children {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (s : eval.query.world.Reached) (n : Usize) :
    Post (eval.query.world.World.app_children w h s n) fun r =>
      Adds C ctx w h 4 r.1 r.2.1 r.2.2 ∧ OnOk r.1 fun v => v.val.length ≤ C.insts := by
  unfold eval.query.world.World.app_children
  size_walk
  all_goals subst_vars
  all_goals size_end

theorem eval_query_world_World_rows_of_element {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (s : eval.query.world.Reached) (at' : eval.query.world.RowsAt)
    (fs : Slice (Usize × Option eval.outcome.Place))
    (out : alloc.vec.Vec eval.query.world.Reached) :
    Post (eval.query.world.World.rows_of_element w h s at' fs out) fun r =>
      Adds C ctx w h fs.val.length r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.val.length ≤ out.val.length + fs.val.length := by
  have loop : Post (eval.query.world.World.rows_of_element_loop w h s at' fs out 0#usize) fun r =>
      Adds C ctx w h fs.val.length r.1 r.2.1 h ∧
        r.2.2.val.length ≤ out.val.length + fs.val.length := by
    unfold eval.query.world.World.rows_of_element_loop
    world_loop (fun x => x.2.2.val ≤ fs.val.length ∧ Fit C ctx w h (x.2.2.val * 1) x.1 h ∧
      x.2.1.val.length ≤ out.val.length + x.2.2.val * 1)
    rintro ⟨w1, o, j⟩ ⟨hj, hf, ho⟩
    have hw1 := hf.caps
    simp only [eval.query.world.World.rows_of_element_loop.body]
    world_auto
  unfold eval.query.world.World.rows_of_element
  refine post_bind loop fun r hr => ?_
  exact post_ok.mpr hr

/-- What the rows of the elements of a list add. -/
def rowChildren (C : Caps) : Nat := C.elems * (C.insts + 2)

set_option maxHeartbeats 800000 in
theorem eval_query_world_World_row_children_loop {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (i : Usize) (is : eval.query.table.IdSet) (k : Option Usize)
    (r : eval.query.table.Record) (hr : r.elems.items.val.length ≤ C.elems) (lid key : Usize) :
    Post (eval.query.world.World.row_children_loop w h i is k (alloc.vec.Vec.new _) r lid key none
      0#usize) fun r =>
      Adds C ctx w h (rowChildren C) r.1 r.2.1 r.2.2 ∧
        OnOk r.1 fun v => v.val.length ≤ rowChildren C := by
  unfold eval.query.world.World.row_children_loop rowChildren
  refine post_loop (fun x => x.2.2.2.2.val ≤ r.elems.items.val.length ∧
    Fit C ctx w h (x.2.2.2.2.val * (C.insts + 2)) x.1 x.2.1 ∧
    x.2.2.1.val.length ≤ 0 + x.2.2.2.2.val * (C.insts + 2) ∧
    OnSome x.2.2.2.1 fun q => StopOf q (Full (held w h + C.elems * (C.insts + 2))))
    ⟨by simp, .refl hw _, by simp, onSome_none.mpr trivial⟩ ?_
  rintro ⟨w1, h1, o, nd, j⟩ ⟨hj, hf, ho, hn⟩
  have hw1 := hf.caps
  have hb : j.val * (C.insts + 2) ≤ C.elems * (C.insts + 2) := Nat.mul_le_mul_right _ (hj.trans hr)
  simp only [eval.query.world.World.row_children_loop.body]
  world_auto

theorem eval_query_world_World_row_children {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (s : eval.query.world.Reached) (l : Usize) (k : Option Usize) :
    Post (eval.query.world.World.row_children w h s l k) fun r =>
      Adds C ctx w h (rowChildren C + 5) r.1 r.2.1 r.2.2 ∧
        OnOk r.1 fun v => v.val.length ≤ rowChildren C := by
  unfold eval.query.world.World.row_children
  world_auto

theorem eval_query_world_World_state_of {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (k : Usize) (s : Slice eval.query.world.Reached) :
    Post (eval.query.world.World.state_of w k s) fun r => Adds C ctx w h 1 r.1 r.2 h := by
  unfold eval.query.world.World.state_of
  world_auto

theorem eval_query_world_World_app_step {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (k n : Usize) :
    Post (eval.query.world.World.app_step w h k n) fun r => Adds C ctx w h 5 r.1 r.2.1 r.2.2 := by
  unfold eval.query.world.World.app_step
  world_auto

theorem eval_query_world_World_row_step {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (k l j : Usize) :
    Post (eval.query.world.World.row_step w h k l j) fun r =>
      Adds C ctx w h (rowChildren C + 10) r.1 r.2.1 r.2.2 := by
  unfold eval.query.world.World.row_step
  world_auto

theorem eval_query_world_World_no_instances (w : eval.query.world.World) (k : Usize) :
    Post (eval.query.world.World.no_instances w k) fun _ => True := by
  unfold eval.query.world.World.no_instances
  size_auto

theorem eval_query_world_World_walk_step {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (k p : Usize) (s : eval.heap.Seg) :
    Post (eval.query.world.World.walk_step w h k p s) fun r =>
      Adds C ctx w h (rowChildren C + 10) r.1 r.2.1 r.2.2 := by
  unfold eval.query.world.World.walk_step
  world_auto

/-- What the walk along a path that a value names adds. -/
def walkSteps (C : Caps) : Nat := C.path * (rowChildren C + 10)

theorem eval_query_world_World_walk_loop {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (k : Usize) (steps : alloc.vec.Vec (Usize × Usize × eval.heap.Seg))
    (hs : steps.val.length ≤ C.path) (n : Usize) (hn : n.val = steps.val.length) :
    Post (eval.query.world.World.walk_loop w.ctx.program w.ctx.annotations w.ctx.tables
      w.ctx.request w.kind w.table w.finished w.waiting w.prev w.changed w.later w.made w.asked
      w.wanted w.runs w.gives w.stack w.paths w.named w.met w.ways w.walk_index w.walks w.globals
      w.global_sets h k steps n) fun r => Adds C ctx w h (walkSteps C) r.1 r.2.1 r.2.2 := by
  unfold eval.query.world.World.walk_loop walkSteps
  refine post_loop (fun (p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, m, ws,
      pi, v6, kt, v7, h1, _, j) => ∃ c, c + j.val = steps.val.length ∧
        Fit C ctx w h (c * (rowChildren C + 10))
        { ctx := { program := p, annotations := a, tables := t, request := r }, kind := k,
          table := pt, finished := v, waiting := v1, prev := v2, changed := b, later := is,
          made := v3, asked := v4, wanted := v5, runs := i, gives := i1, stack := ns, paths := p1,
          named := np, met := m, ways := ws, walk_index := pi, walks := v6, globals := kt,
          global_sets := v7 } h1) ⟨0, by omega, .refl hw _⟩ ?_
  rintro ⟨p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, m, ws, pi, v6, kt,
    v7, h1, _, j⟩ ⟨c, hj, hf⟩
  have hw1 := hf.caps
  have hb : c * (rowChildren C + 10) ≤ C.path * (rowChildren C + 10) :=
    Nat.mul_le_mul_right _ (by omega)
  simp only [eval.query.world.World.walk_loop.body]
  size_walk
  all_goals try (refine ⟨c + 1, by scalar_tac, ?_⟩)
  all_goals size_end

theorem eval_query_world_World_walk {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : Usize) (hp : PathIn h.cells.val C.path p.val) :
    Post (eval.query.world.World.walk w h p) fun r =>
      Adds C ctx w h (walkSteps C + 1) r.1 r.2.1 r.2.2 := by
  unfold eval.query.world.World.walk
  size_walk
  · rename_i h1 hg hs _ index _ walks _ k steps hl
    refine post_mono (eval_query_world_World_walk_loop
      (w := { w with walk_index := index, walks := walks })
      (hw.carry rfl rfl rfl rfl hg) k steps hl steps.len (by simp)) fun r hr => ?_
    obtain ⟨hr1, hr2, hr3, hr4⟩ := hr
    simp only [held] at hr1 hr3 hr4 ⊢
    size_end
  all_goals size_end

theorem eval_query_world_World_size_read {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (i e : Usize) (s : eval.query.table.IdSet) :
    Post (eval.query.world.World.size_read w h i e s) fun r =>
      Adds C ctx w h 2 r.1 r.2.1 r.2.2.1 ∧
        r.2.2.2.items.val.length ≤ s.items.val.length + 2 := by
  unfold eval.query.world.World.size_read
  world_auto

theorem eval_query_world_World_unit_reads_of {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p m u : Usize) (hp : PathIn h.cells.val C.path p.val) :
    Post (eval.query.world.World.unit_reads_of w h p m u) fun r =>
      Adds C ctx w h (walkSteps C + 4) r.1 r.2.1 r.2.2 := by
  unfold eval.query.world.World.unit_reads_of
  world_auto

/-- What the ways of the units that a value names add. -/
def unitWays (C : Caps) : Nat := C.units * (walkSteps C + 4)

theorem eval_query_world_World_unit_ways {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (fs : Slice (Usize × Usize × Usize)) (hl : fs.val.length ≤ C.units)
    (hp : ∀ f ∈ fs.val, PathIn h.cells.val C.path f.1.val) :
    Post (eval.query.world.World.unit_ways w h fs) fun r =>
      Adds C ctx w h (unitWays C) r.1 r.2.1 r.2.2 ∧
        OnOk r.1 fun s => s.items.val.length ≤ C.units := by
  unfold eval.query.world.World.unit_ways unitWays
  refine post_bind eval_query_table_IdSet_new fun s hs => ?_
  unfold eval.query.world.World.unit_ways_loop
  refine post_loop (fun x => x.2.2.2.val ≤ fs.val.length ∧
    Fit C ctx w h (x.2.2.2.val * (walkSteps C + 4)) x.1 x.2.1 ∧
    x.2.2.1.items.val.length ≤ x.2.2.2.val)
    ⟨by simp, .refl hw _, by simp [hs]⟩ ?_
  rintro ⟨w1, h1, o, j⟩ ⟨hj, hf, ho⟩
  have hw1 := hf.caps
  have hg := hf.cells
  have hb : j.val * (walkSteps C + 4) ≤ C.units * (walkSteps C + 4) :=
    Nat.mul_le_mul_right _ (hj.trans hl)
  have hp1 : ∀ f, fs.val[j.val]? = some f → PathIn h1.cells.val C.path f.1.val :=
    fun f hf => (hp f (List.mem_of_getElem? hf)).mono hg
  simp only [eval.query.world.World.unit_ways_loop.body]
  size_walk
  all_goals try exact hp1 _ (by assumption)
  all_goals size_end

end Lemma.Size
