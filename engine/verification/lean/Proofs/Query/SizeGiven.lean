module

public import Proofs.Query.SizeWorld
public import Proofs.Encode.Tys
public import Proofs.Heap.Same
public import Proofs.Heap.Mono

/-! The sizes of the rules of a `given` of a world of the query (`world.rs`): what a request
supplies, the rows that it gives and the elements of the fallback. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs Lemma.Link.HeapSpec Lemma.Link

namespace Lemma.Size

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
    refine post_mono (post_spec (Link.Encode.same_ids_spec us ts)) fun b hb h => ⟨us, rfl, ?_⟩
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
  unfold eval.cells.value_list eval.heap.Heap.intern
  refine post_bind (eval_heap_Heap_find h (alloc.vec.Vec.deref ts)) fun o ho => ?_
  rw [vec_deref] at ho
  cases o with
  | some i => exact post_ok.mpr (ho i rfl)
  | none =>
    size_walk
    all_goals
      rename_i _ hl _ _ v hv i hi _ _ _ _ _ _ _
      have e : i.val = v.val.length - 1 := by size_arith
      refine ⟨by rw [hv] at e; simp [hv, e], ?_⟩
      simp [listLen, e, hv, hl _ rfl]

theorem eval_copies_one_id (t : Usize) :
    Post (eval.copies.one_id t) fun v => v.val = [t] := by
  unfold eval.copies.one_id
  size_walk
  rename_i h
  rw [h]
  rfl

/-- The outcomes that a request may supply: one violation, and a list of one row. -/
theorem eval_query_astep_supplied_outcomes (c : eval.context.Ctx) (h : eval.heap.Heap)
    (p : eval.outcome.Place) (b : Bool) :
    Post (eval.query.astep.supplied_outcomes c h p b) fun r => Grew h 8 r.2 ∧
      r.1.val.length ≤ 2 ∧ OutsIn 1 r.2.cells.val r.1.val := by
  unfold eval.query.astep.supplied_outcomes
  size_walk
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
    Post (eval.query.world.World.key_open w h i l) fun r => Fit C ctx w h 1 r.2.1 r.2.2 := by
  unfold eval.query.world.World.key_open
  world_auto

theorem eval_query_world_World_supplies {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (f l : Usize) :
    Post (eval.query.world.World.supplies w h f l) fun r => Fit C ctx w h 1 r.2.1 r.2.2 := by
  unfold eval.query.world.World.supplies
  world_auto

theorem eval_request_Request_lookup (rq : eval.request.Request) (key : Usize) :
    Post (eval.request.Request.lookup rq key) fun o => OnSome o (Supplied rq) := post_iff.mpr fun o h => by
  cases o with
  | none => trivial
  | some v => exact ⟨key, h⟩

theorem eval_query_world_World_known_paths {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (v : Usize) (hv : Supplied w.ctx.request v) :
    Post (eval.query.world.World.known_paths w h v) fun r =>
      OnErr r.1 (Full C.tree) ∧ Fit C ctx w h 0 r.2 h := by
  unfold eval.query.world.World.known_paths
  refine post_bind (hw.cap.tree v hv) ?_
  intro r hr
  world_auto

theorem eval_query_world_World_unsettled_loop (w : eval.query.world.World)
    (k : eval.given.KnownPaths) (b : Bool) (i : Usize) :
    Post (eval.query.world.World.unsettled_loop w k b i)
      fun (p, a, t, r, k, pt, v, v1, v2, b, is, v3, v4, v5, i, i1, ns, p1, np, m, ws, pi, v6, kt, v7,
        _) =>
        ({ ctx := { program := p, annotations := a, tables := t, request := r }, kind := k,
           table := pt, finished := v, waiting := v1, prev := v2, changed := b, later := is,
           made := v3, asked := v4, wanted := v5, runs := i, gives := i1, stack := ns, paths := p1,
           named := np, met := m, ways := ws, walk_index := pi, walks := v6, globals := kt,
           global_sets := v7 } : eval.query.world.World) = w := by
  unfold eval.query.world.World.unsettled_loop
  refine post_loop (fun _ => True) trivial ?_
  rintro ⟨v, j⟩ -
  simp only [eval.query.world.World.unsettled_loop.body]
  world_auto

theorem eval_query_world_World_unsettled {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (f l : Usize) :
    Post (eval.query.world.World.unsettled w h f l) fun r =>
      OnErr r.1 (Full C.tree) ∧ Fit C ctx w h 2 r.2.1 r.2.2 := by
  unfold eval.query.world.World.unsettled
  size_walk
  all_goals subst_vars
  all_goals size_end

/-! ## Elements -/

theorem eval_query_world_add_elements_loop {m : Nat} (h : eval.heap.Heap) (v : Usize)
    (e : eval.query.world.Elems) (n : Usize) (hn : n.val ≤ m) :
    Post (eval.query.world.add_elements_loop h v e n 0#usize) fun r =>
      OnStop r.1 (Full (h.cells.val.length + 2 * m)) ∧ Grew h (2 * m) r.2.1 := by
  unfold eval.query.world.add_elements_loop
  refine post_loop (fun x => x.2.2.val ≤ n.val ∧ Grew h (x.2.2.val * 2) x.1)
    ⟨Nat.zero_le _, (Grew.refl h).mono (Nat.zero_le _)⟩ ?_
  rintro ⟨h1, e1, j⟩ ⟨hj, hg⟩
  simp only [eval.query.world.add_elements_loop.body]
  world_auto

theorem eval_query_world_add_elements {m : Nat} (h : eval.heap.Heap) (v : Usize)
    (e : eval.query.world.Elems) (hn : listLen h.cells.val v.val ≤ m) :
    Post (eval.query.world.add_elements h v e) fun r =>
      OnStop r.1 (Full (h.cells.val.length + 2 * m)) ∧ Grew h (2 * m) r.2.1 := by
  unfold eval.query.world.add_elements
  refine post_bind (eval_cells_list_len h v) fun o ho => ?_
  refine post_ok_bind (eval_query_world_add_elements_loop h v e _ ?_)
  cases o with
  | none => simp
  | some n => simpa [ho n rfl] using hn

theorem eval_query_world_add_list_elements_loop {m n : Nat} (h : eval.heap.Heap)
    (e : eval.query.world.Elems) (ls : alloc.vec.Vec Usize) (hl : ls.val.length ≤ m)
    (hn : ListsIn n h.cells.val ls.val) :
    Post (eval.query.world.add_list_elements_loop h e ls 0#usize) fun r =>
      OnStop r.1 (Full (h.cells.val.length + m * (2 * n))) ∧ Grew h (m * (2 * n)) r.2.1 := by
  unfold eval.query.world.add_list_elements_loop
  refine post_loop (fun x => x.2.2.val ≤ ls.val.length ∧ Grew h (x.2.2.val * (2 * n)) x.1)
    ⟨Nat.zero_le _, (Grew.refl h).mono (Nat.zero_le _)⟩ ?_
  rintro ⟨h1, e1, j⟩ ⟨hj, hg⟩
  simp only [eval.query.world.add_list_elements_loop.body]
  world_auto

theorem eval_query_world_add_list_elements {m n i : Nat} (h : eval.heap.Heap)
    (r : eval.query.table.Rep) (e : eval.query.world.Elems) (hr : RepIn n h.cells.val i m r) :
    Post (eval.query.world.add_list_elements h r e) fun r =>
      OnStop r.1 (Full (h.cells.val.length + m * (2 * n))) ∧ Grew h (m * (2 * n)) r.2.1 := by
  unfold eval.query.world.add_list_elements
  world_auto

theorem eval_query_world_given_rows {m n i : Nat} (c : eval.context.Ctx) (h : eval.heap.Heap)
    (s : Option Usize) (ty : ir.syntax.Ty) (r : eval.query.table.Rep) (e : eval.query.world.Elems)
    (hr : RepIn n h.cells.val i m r) :
    Post (eval.query.world.given_rows c h s ty r e) fun r =>
      OnStop r.1 (Full (h.cells.val.length + m * (2 * n))) ∧ Grew h (m * (2 * n)) r.2.1 := by
  unfold eval.query.world.given_rows
  world_auto

/-! ## The rules of a `given` -/

theorem eval_query_world_World_fallback_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (f : Usize) (b : Option Usize) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.fallback_elements w f b e) fun r => Adds C ctx w h 1 r.1 r.2.1 h := by
  unfold eval.query.world.World.fallback_elements
  world_auto

theorem eval_query_world_World_supplied_rules_loop (h : eval.heap.Heap)
    (r : eval.query.table.Rep) (e : eval.query.world.Elems)
    (os : alloc.vec.Vec eval.outcome.Outcome) (ho : os.val.length ≤ 2)
    (hv : OutsIn 1 h.cells.val os.val) :
    Post (eval.query.world.World.supplied_rules_loop h r e os 0#usize) fun r =>
      OnStop r.1 (Full (h.cells.val.length + 4)) ∧ Grew h 4 r.2.1 := by
  unfold eval.query.world.World.supplied_rules_loop
  refine post_loop (fun x => x.2.2.2.val ≤ os.val.length ∧ Grew h (x.2.2.2.val * 2) x.1)
    ⟨Nat.zero_le _, (Grew.refl h).mono (Nat.zero_le _)⟩ ?_
  rintro ⟨h1, r1, e1, j⟩ ⟨hj, hg⟩
  simp only [eval.query.world.World.supplied_rules_loop.body]
  world_auto

theorem eval_query_world_World_supplied_rules {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (r : eval.query.table.Rep)
    (e : eval.query.world.Elems) :
    Post (eval.query.world.World.supplied_rules w h p r e) fun r =>
      Adds C ctx w h 12 r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.supplied_rules
  world_auto

/-- What the rules of a `given` add, for a set of outcomes with `m` lists of `n` elements. -/
def givenRules (C : Caps) : Nat := C.lists * (2 * C.len) + C.tree + 17

theorem eval_query_world_World_given_rules {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (s r : eval.query.table.Rep)
    (e : eval.query.world.Elems) (hs : RepCap C h.cells.val s) :
    Post (eval.query.world.World.given_rules w h p s r e) fun r =>
      Adds C ctx w h (givenRules C) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.given_rules givenRules
  world_auto

end Lemma.Size
