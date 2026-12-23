module

public import Proofs.Query.SizeWorld
public import Proofs.Query.SizeListRows
public import Proofs.Query.DirectLate
public import Proofs.Encode.Tys
public import Proofs.Heap.Same
public import Proofs.Heap.Mono

/-! The sizes of the rules of a `given` of a world of the query (`world.rs`): what a request
supplies, the rows that it gives and the elements of the fallback. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.HeapSpec Lemma.Link

namespace Lemma.Size

open plan.occurrences.Direct.Insts Lemma.Link.WorldStorage Lemma.Link.QueryTable

variable {C : Caps} {ctx : eval.context.Ctx}

/-! ## The elements of the list that is made -/

theorem eval_heap_view (h : eval.heap.Heap) (c : eval.heap.Cell) :
    Post (eval.heap.view h c) fun d => ∀ ts, d = .List ts → ts.val.length = cellLen c := by
  refine post_iff.mpr fun d hd ts e => ?_
  have hd := (view_eq_ok_iff _ _ _).mp hd
  subst e
  cases c <;> simp only [CellDraft] at hd
  rw [hd.2, spanOf_length hd.1]
  rfl

theorem eval_heap_same_draft (a : eval.heap.Draft) (ts : Slice Usize) :
    Post (eval.heap.same_draft a (.List ts)) fun b =>
      b = true → ∃ us, a = .List us ∧ us.val.length = ts.val.length := by
  cases a
  case List us =>
    unfold eval.heap.same_draft
    refine post_mono (post_spec (Lemma.Link.Tt_same_ids us ts)) fun b hb h => ⟨us, rfl, ?_⟩
    rw [hb.mp h]
  all_goals
    unfold eval.heap.same_draft
    exact post_ok.mpr (by simp)

theorem eval_heap_Heap_find (h : eval.heap.Heap) (ts : Slice Usize) :
    Post (eval.heap.Heap.find h (.List ts)) fun o => ∀ i, o = some i →
      i.val < h.cells.val.length ∧ listLen h.cells.val i.val = ts.val.length := by
  unfold eval.heap.Heap.find eval.heap.Heap.find_loop
  size_walk
  refine post_loop (fun x => ∀ i, x.2.1 = some i →
      i.val < h.cells.val.length ∧ listLen h.cells.val i.val = ts.val.length) (by simp) ?_
  rintro ⟨k, o, n⟩ ho
  simp only [eval.heap.Heap.find_loop.body]
  size_walk
  all_goals try assumption
  all_goals
    rename_i c hc d hd b hb _ _ _ _ _ _
    rintro i ⟨⟩
    obtain ⟨us, rfl, hu⟩ := hb (by assumption)
    exact ⟨(List.getElem?_eq_some_iff.mp hc).1, by simp [listLen, hc, ← hd us rfl, hu]⟩

theorem eval_cells_value_list (h : eval.heap.Heap) (ts : alloc.vec.Vec Usize) :
    Post (eval.cells.value_list h ts) fun r => Grew h 1 r.2 ∧
      r.1.val < r.2.cells.val.length ∧ listLen r.2.cells.val r.1.val = ts.val.length := by
  refine post_and ?_ ?_
  · unfold eval.cells.value_list
    size_auto
  unfold eval.cells.value_list eval.heap.Heap.intern eval.heap.Heap.insert_new eval.heap.Heap.publish
  refine post_bind (eval_heap_Heap_find h (alloc.vec.Vec.deref ts)) fun o ho => ?_
  rw [Lemma.Proofs.deref_val] at ho
  cases o with
  | some i => exact post_ok.mpr (ho i rfl)
  | none =>
    size_walk
    all_goals
      rename_i _ hl _ _ v hv i hi _ _ _ _ _ _ _
      have e : i.val = v.val.length - 1 := by size_arith
      refine ⟨by rw [hv] at e; simp [hv, e], ?_⟩
      simp [listLen, e, hv, hl _ rfl]

private theorem single_list (h : eval.heap.Heap) (t : Usize) :
    eval.heap.Heap.intern h (.List (Array.to_slice (Array.make 1#usize [t]))) =
      eval.cells.value_list h (.from [t] (by simp; scalar_tac)) := rfl

/-- The outcomes that a request may supply: one violation, and a list of one row. -/
theorem eval_query_astep_supplied_outcomes (c : eval.context.Ctx) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (b : Bool) :
    Post (eval.query.astep.supplied_outcomes Lemma_irEvalQueryAstepSupplyBuffer c h p b ()) fun r =>
      ∃ os, r.1 = .Ok os ∧ Grew h 8 r.2.1 ∧ os.val.length ≤ 2 ∧ OutsIn 1 r.2.1.cells.val os.val := by
  unfold eval.query.astep.supplied_outcomes
  simp only [eval.given.try_row,Lemma_irEvalQueryAstepSupplyBuffer.shape_failure, HeapSpec.copy_ty_ok,
    Lemma_irEvalStepsApplicationBuffer.extend, Lemma_irEvalStepsApplicationBuffer.«instance»,
    Lemma_irEvalStepsApplicationBuffer.value, Lemma_irEvalStepsListBuffer.ready,
    Lemma_irEvalStepsListBuffer.list, Lemma_irPlanTypingSlot.store, lift, single_list,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  size_walk
  all_goals refine ⟨_,rfl,?_⟩
  · simp [OutsIn, (Grew.refl h).mono]
  all_goals
    refine ⟨by size_done, by simp [*], fun v hv => ?_⟩
    simp_all

/-! ## What is unsettled -/

theorem eval_query_world_World_facts {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : Usize) :
    Post (eval.query.world.World.facts w h p) fun r => Fit C ctx w h 0 r.2 h := by
  unfold eval.query.world.World.facts
  world_auto

theorem eval_query_world_World_key_open {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (i l : Usize) :
    Post (eval.query.world.World.key_open Lemma_irEvalPathsPathBuffer
      Lemma_irEvalStepsApplicationBuffer w h i l ()) fun r => Fit C ctx w h 1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.key_open
  simp only [Lemma_irEvalStepsApplicationBuffer.extend,Std.bind_assoc,uncurry,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

theorem eval_query_world_World_supplies {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (f l : Usize) :
    Post (eval.query.world.World.supplies w h f l) fun r => Fit C ctx w h 1 r.2.1 r.2.2 := by
  unfold eval.query.world.World.supplies eval.query.world.World.try_supplies
  simp only [Std.bind_assoc]
  world_auto

theorem eval_request_Request_lookup (rq : eval.request.Request) (key : Usize) :
    Post (eval.request.Request.lookup rq key) fun o => OnSome o (Supplied rq) := post_iff.mpr fun o h => by
  cases o with
  | none => trivial
  | some v => exact ⟨key, h⟩

/-! ## Elements -/

theorem eval_query_world_add_elements_loop {m : Nat} (h : eval.heap.Heap) (v : Usize)
    (e : eval.query.world.Elems) (n : Usize) (hn : n.val ≤ m) :
    Post (eval.query.world.add_elements_loop Lemma_irEvalCellsRowBuffer directIds h v e () n 0#usize) fun r =>
      OnStop r.1 (Full (h.cells.val.length + 2 * m)) ∧ Grew h (2 * m) r.2.1 := by
  unfold eval.query.world.add_elements_loop
  refine post_loop (fun x => x.2.2.2.val ≤ n.val ∧ Grew h (x.2.2.2.val * 2) x.1)
    ⟨Nat.zero_le _, (Grew.refl h).mono (Nat.zero_le _)⟩ ?_
  rintro ⟨h1, e1, ⟨⟩, j⟩ ⟨hj, hg⟩
  simp only [eval.query.world.add_elements_loop.body,Lists.direct_row,
    direct_insert_id,eval.query.astep.lists.allocated,Std.bind_assoc,uncurry,
    bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto

theorem eval_query_world_add_elements {m : Nat} (h : eval.heap.Heap) (v : Usize)
    (e : eval.query.world.Elems) (hn : listLen h.cells.val v.val ≤ m) :
    Post (eval.query.world.add_elements Lemma_irEvalCellsRowBuffer directIds h v e ()) fun r =>
      OnStop r.1 (Full (h.cells.val.length + 2 * m)) ∧ Grew h (2 * m) r.2.1 := by
  unfold eval.query.world.add_elements
  refine post_bind (eval_cells_list_len h v) fun o ho => ?_
  refine post_ok_bind (eval_query_world_add_elements_loop h v e _ ?_)
  cases o with
  | none => simp
  | some n => simpa [ho n rfl] using hn

theorem eval_query_world_add_list_elements_loop {m n : Nat} (h : eval.heap.Heap)
    (e : eval.query.world.Elems) (ls : Slice Usize) (hl : ls.val.length ≤ m)
    (hn : ListsIn n h.cells.val ls.val) :
    Post (eval.query.world.add_list_elements_loop Lemma_irEvalCellsRowBuffer directIds h e () ls 0#usize) fun r =>
      OnStop r.1 (Full (h.cells.val.length + m * (2 * n))) ∧ Grew h (m * (2 * n)) r.2.1 := by
  unfold eval.query.world.add_list_elements_loop
  refine post_loop (fun x => x.2.2.2.val ≤ ls.val.length ∧ Grew h (x.2.2.2.val * (2 * n)) x.1)
    ⟨Nat.zero_le _, (Grew.refl h).mono (Nat.zero_le _)⟩ ?_
  rintro ⟨h1, e1, ⟨⟩, j⟩ ⟨hj, hg⟩
  simp only [eval.query.world.add_list_elements_loop.body]
  world_auto

theorem eval_query_world_add_list_elements {m n i : Nat} (h : eval.heap.Heap)
    (r : eval.query.table.Rep) (e : eval.query.world.Elems) (hr : RepIn n h.cells.val i m r) :
    Post (eval.query.world.add_list_elements Lemma_irEvalCellsRowBuffer directIds h r e ()) fun r =>
      OnStop r.1 (Full (h.cells.val.length + m * (2 * n))) ∧ Grew h (m * (2 * n)) r.2.1 := by
  unfold eval.query.world.add_list_elements
  world_auto

/-! ## The rules of a `given` -/

theorem no_insert_stop {a b dst : eval.query.table.IdSet}
    {m s : plan.occurrences.Direct} {reason : eval.storage.Stop}
    (call : eval.query.table.IdSet.try_insert_all directIds a b m = Result.ok (.Err reason,dst,s)) :
    False := by
  cases m
  obtain ⟨_,eq⟩ := (direct_insert_writes a b).out call
  cases eq

theorem eval_query_world_World_fallback_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (f : Usize) (b : Option Usize) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.fallback_elements Lemma_irEvalQueryWorldRecordBuffer directIds w f b e ()) fun r => Adds C ctx w h 1 r.1 r.2.1 h := by
  unfold eval.query.world.World.fallback_elements
  simp only [try_recall_eq,eval.query.world.Elems.try_add,eval.query.astep.lists.allocated,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto
  all_goals exact (no_insert_stop (by assumption)).elim

theorem eval_query_world_World_supplied_rules_loop (h : eval.heap.Heap)
    (r : eval.query.table.Rep) (e : eval.query.world.Elems)
    (os : alloc.vec.Vec eval.outcome.Outcome) (ho : os.val.length ≤ 2)
    (hv : OutsIn 1 h.cells.val os.val) :
    Post (eval.query.world.World.supplied_rules_loop Lemma_irEvalCellsRowBuffer directIds h r e () os 0#usize) fun r =>
      OnStop r.1 (Full (h.cells.val.length + 4)) ∧ Grew h 4 r.2.1 := by
  unfold eval.query.world.World.supplied_rules_loop
  refine post_loop (fun x => x.2.2.2.2.val ≤ os.val.length ∧ Grew h (x.2.2.2.2.val * 2) x.1)
    ⟨Nat.zero_le _, (Grew.refl h).mono (Nat.zero_le _)⟩ ?_
  rintro ⟨h1, r1, e1, ⟨⟩, j⟩ ⟨hj, hg⟩
  simp only [eval.query.world.World.supplied_rules_loop.body,eval.query.table.Rep.try_add,
    direct_empty_parts,join_eq,eval.query.astep.lists.allocated,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  world_auto
  rename_i call
  obtain ⟨_,eq⟩ := (direct_join_writes _ _).out call
  cases eq

theorem eval_query_world_World_supplied_rules {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (r : eval.query.table.Rep)
    (e : eval.query.world.Elems) :
    Post (eval.query.world.World.supplied_rules Lemma_irEvalQueryAstepSupplyBuffer
      Lemma_irEvalCellsRowBuffer directIds w h p r e ()) fun r =>
      Adds C ctx w h 12 r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.supplied_rules
  refine post_bind (post_iff.mpr fun _ _ => True.intro) ?_
  intro b _
  refine post_bind (eval_query_astep_supplied_outcomes w.ctx h p b) ?_
  rintro ⟨res, heap1, ⟨⟩⟩ ⟨os,eq,hg,ho,hv⟩
  dsimp only at eq hg ho hv
  subst res
  simp only [uncurry,eval.query.astep.lists.allocated,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  refine post_bind (eval_query_world_World_supplied_rules_loop heap1 r e os ho hv) ?_
  rintro ⟨res,heap2,rep2,el2,⟨⟩⟩ ⟨stop,more⟩
  dsimp only at stop more
  refine post_ok.mpr ⟨stop.mono (fun h => h.mono ?_), hw.mono (hg.cells.trans more.cells),
    hg.cells.trans more.cells, ?_, Nat.le_refl _, rfl⟩ <;>
    (have := hg.size; have := more.size; simp only [held]; omega)

/-- What the rules of a `given` add, for a set of outcomes with `m` lists of `n` elements. -/
def givenRules (C : Caps) : Nat := C.lists * (2 * C.len) + C.tree + 17

end Lemma.Size
