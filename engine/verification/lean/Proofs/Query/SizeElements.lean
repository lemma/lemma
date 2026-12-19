module

public import Proofs.Query.SizeGiven
public import Proofs.Query.SizeRules

/-! The sizes of the rules of the elements of a place (`World::elements` of `world.rs`). -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

variable {C : Caps} {ctx : eval.context.Ctx}

theorem core_option_Option_expect {T : Type} (o : Option T) (m : Str) :
    Post (core.option.Option.expect o m) fun x => o = some x := by
  cases o with
  | none => exact post_fail
  | some x => exact post_ok.mpr rfl

theorem eval_query_world_World_pass_elements_loop {w : eval.query.world.World}
    {h : eval.heap.Heap} (hw : Held C ctx w h) (p : eval.outcome.Place)
    (s : eval.query.table.IdSet) (e : eval.query.world.Elems) (a : ir.program.Program)
    (b : ir.annotations.Annotations) (t : eval.context.Tables) (r : eval.request.Request) :
    Post (eval.query.world.World.pass_elements_loop w h p s e a b t r 0#usize) fun r =>
      Adds C ctx w h s.items.val.length r.1 r.2.1 h := by
  unfold eval.query.world.World.pass_elements_loop
  world_loop (fun x => x.2.2.val ≤ s.items.val.length ∧ Fit C ctx w h (x.2.2.val * 1) x.1 h)
  rintro ⟨w1, e1, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.pass_elements_loop.body]
  world_auto

theorem eval_query_world_World_pass_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (s : eval.query.table.IdSet)
    (e : eval.query.world.Elems) :
    Post (eval.query.world.World.pass_elements w h p s e) fun r =>
      Adds C ctx w h s.items.val.length r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.pass_elements
  world_auto

theorem eval_query_world_World_member_element {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (j l : Usize) (s : eval.query.table.IdSet) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.member_element w h j l s e) fun r =>
      Adds C ctx w h 2 r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.member_element
  world_auto

theorem eval_query_world_World_member_elements_loop {w : eval.query.world.World}
    {h : eval.heap.Heap} (hw : Held C ctx w h) (s : eval.query.table.IdSet)
    (e : eval.query.world.Elems) (l : Usize) (js : alloc.vec.Vec Usize)
    (hn : js.val.length ≤ C.insts) :
    Post (eval.query.world.World.member_elements_loop w h s e l js 0#usize) fun r =>
      Adds C ctx w h (2 * C.insts) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.member_elements_loop
  world_loop (fun x => x.2.2.2.val ≤ js.val.length ∧
    Fit C ctx w h (x.2.2.2.val * 2) x.1 x.2.1)
  rintro ⟨w1, h1, e1, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.member_elements_loop.body]
  world_auto

theorem eval_query_world_World_member_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (s : eval.query.table.IdSet)
    (e : eval.query.world.Elems) :
    Post (eval.query.world.World.member_elements w h p s e) fun r =>
      Adds C ctx w h (2 * C.insts + 1) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.member_elements
  world_auto

theorem eval_query_world_World_picked_elements_loop {w : eval.query.world.World}
    {h : eval.heap.Heap} (hw : Held C ctx w h) (e : eval.query.world.Elems)
    (s : eval.query.table.IdSet) (hn : s.items.val.length ≤ C.elems) :
    Post (eval.query.world.World.picked_elements_loop w h e s 0#usize) fun r =>
      Adds C ctx w h C.elems r.1 r.2.1 h := by
  unfold eval.query.world.World.picked_elements_loop
  world_loop (fun x => x.2.2.val ≤ s.items.val.length ∧
    Fit C ctx w h (x.2.2.val * 1) x.1 h)
  rintro ⟨w1, e1, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.picked_elements_loop.body]
  world_auto

theorem eval_query_world_World_picked_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.picked_elements w h p e) fun r =>
      Adds C ctx w h (C.elems + 1) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.picked_elements
  world_auto

theorem eval_query_world_World_end_element {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (l : Usize) (b : Bool) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.end_element w h l b e) fun r =>
      Adds C ctx w h 3 r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.end_element
  world_auto

theorem eval_query_world_World_end_elements_loop0 {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (e : eval.query.world.Elems) (js : alloc.vec.Vec Usize)
    (hn : js.val.length ≤ C.lists) :
    Post (eval.query.world.World.end_elements_loop0 w h e js 0#usize) fun r =>
      Adds C ctx w h (3 * C.lists) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.end_elements_loop0
  world_loop (fun x => x.2.2.2.val ≤ js.val.length ∧
    Fit C ctx w h (x.2.2.2.val * 3) x.1 x.2.1)
  rintro ⟨w1, h1, e1, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.end_elements_loop0.body]
  world_auto

theorem eval_query_world_World_end_elements_loop1 {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (e : eval.query.world.Elems) (js : alloc.vec.Vec Usize)
    (hn : js.val.length ≤ C.lists) :
    Post (eval.query.world.World.end_elements_loop1 w h e js 0#usize) fun r =>
      Adds C ctx w h (3 * C.lists) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.end_elements_loop1
  world_loop (fun x => x.2.2.2.val ≤ js.val.length ∧
    Fit C ctx w h (x.2.2.2.val * 3) x.1 x.2.1)
  rintro ⟨w1, h1, e1, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.end_elements_loop1.body]
  world_auto

theorem eval_query_world_World_end_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.end_elements w h p e) fun r =>
      Adds C ctx w h (3 * C.lists + 1) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.end_elements
  world_auto

theorem eval_query_world_World_condition {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (l c k : Usize) :
    Post (eval.query.world.World.condition w h p l c k) fun r =>
      Adds C ctx w h 5 r.1 r.2.1 r.2.2 := by
  unfold eval.query.world.World.condition
  world_auto

/-- The conditions that `find` reads of one list: at most one of each element. -/
theorem eval_query_world_World_conditions_loop {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (l c n : Usize) (hn : n.val ≤ C.len) (b : Bool) :
    Post (eval.query.world.World.conditions_loop w h p l c n (alloc.vec.Vec.new Usize)
      (alloc.vec.Vec.new eval.query.table.Rep) (alloc.vec.Vec.new Bool) b) fun r =>
      Adds C ctx w h (5 * C.len) r.1 r.2.1 r.2.2 ∧
        OnOk r.1 fun x => x.reps.val.length ≤ C.len := by
  unfold eval.query.world.World.conditions_loop
  world_loop (fun x => x.2.2.2.1.val.length ≤ n.val ∧
    Fit C ctx w h (x.2.2.2.1.val.length * 5) x.1 x.2.1)
  rintro ⟨w1, h1, ts, rs, fs, go⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.conditions_loop.body]
  world_auto

theorem eval_query_world_World_conditions {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (l c : Usize)
    (hl : listLen h.cells.val l.val ≤ C.len) :
    Post (eval.query.world.World.conditions w h p l c) fun r =>
      Adds C ctx w h (5 * C.len) r.1 r.2.1 r.2.2 ∧
        OnOk r.1 fun x => x.reps.val.length ≤ C.len := by
  unfold eval.query.world.World.conditions
  refine post_bind (eval_cells_list_len h l) fun o ho => ?_
  refine post_bind (core_option_Option_expect o _) fun n hn => ?_
  exact eval_query_world_World_conditions_loop hw p l c n (by rw [ho n hn]; exact hl) true

theorem eval_query_world_World_found_elements_loop {w : eval.query.world.World}
    {h : eval.heap.Heap} (hw : Held C ctx w h) (e : eval.query.world.Elems)
    (c : eval.query.world.Conditions) (hn : c.reps.val.length ≤ C.len) :
    Post (eval.query.world.World.found_elements_loop w h e c 0#usize) fun r =>
      Adds C ctx w h C.len r.1 r.2.1 h := by
  unfold eval.query.world.World.found_elements_loop
  world_loop (fun x => x.2.2.val ≤ c.reps.val.length ∧
    Fit C ctx w h (x.2.2.val * 1) x.1 h)
  rintro ⟨w1, e1, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.found_elements_loop.body]
  world_auto

theorem eval_query_world_World_found_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (l c : Usize) (e : eval.query.world.Elems)
    (hl : listLen h.cells.val l.val ≤ C.len) :
    Post (eval.query.world.World.found_elements w h p l c e) fun r =>
      Adds C ctx w h (6 * C.len) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.found_elements
  world_auto

theorem eval_query_world_World_found_in_lists_loop {w : eval.query.world.World}
    {h : eval.heap.Heap} (hw : Held C ctx w h) (p : eval.outcome.Place) (ls : Slice Usize)
    (hn : ls.val.length ≤ C.lists) (hl : ListsIn C.len h.cells.val ls.val) (c : Usize)
    (e : eval.query.world.Elems) :
    Post (eval.query.world.World.found_in_lists_loop w h p ls c e 0#usize) fun r =>
      Adds C ctx w h (C.lists * (6 * C.len)) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.found_in_lists_loop
  world_loop (fun x => x.2.2.2.val ≤ ls.val.length ∧
    Fit C ctx w h (x.2.2.2.val * (6 * C.len)) x.1 x.2.1)
  rintro ⟨w1, h1, e1, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.found_in_lists_loop.body]
  world_auto

theorem eval_query_world_World_found_in_lists {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (ls : Slice Usize)
    (hn : ls.val.length ≤ C.lists) (hl : ListsIn C.len h.cells.val ls.val) (c : Usize)
    (e : eval.query.world.Elems) :
    Post (eval.query.world.World.found_in_lists w h p ls c e) fun r =>
      Adds C ctx w h (C.lists * (6 * C.len)) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.found_in_lists
  world_auto

theorem eval_query_world_World_find_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.find_elements w h p e) fun r =>
      Adds C ctx w h (C.lists * (6 * C.len) + 1) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.find_elements
  world_auto

theorem eval_query_world_World_late_add {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.late_add w p e) fun r =>
      Adds C ctx w h 1 r.1 r.2.1 h := by
  unfold eval.query.world.World.late_add
  world_auto

theorem eval_query_world_World_late_pending_loop {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (s : eval.query.table.IdSet) (hn : s.items.val.length ≤ C.elems)
    (e : eval.query.world.Elems) :
    Post (eval.query.world.World.late_pending_loop w h s e 0#usize) fun r =>
      Adds C ctx w h C.elems r.1 r.2.1 h := by
  unfold eval.query.world.World.late_pending_loop
  world_loop (fun x => x.2.2.val ≤ s.items.val.length ∧
    Fit C ctx w h (x.2.2.val * 1) x.1 h)
  rintro ⟨w1, e1, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.late_pending_loop.body]
  world_auto

theorem eval_query_world_World_late_pending {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (s : eval.query.table.IdSet) (hn : s.items.val.length ≤ C.elems)
    (e : eval.query.world.Elems) :
    Post (eval.query.world.World.late_pending w h s e) fun r =>
      Adds C ctx w h C.elems r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.late_pending
  world_auto

theorem eval_query_world_World_late_of_element {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.late_of_element w h p e) fun r =>
      Adds C ctx w h (C.elems + 1) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.late_of_element
  world_auto

theorem eval_query_world_World_late_of_pick {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.late_of_pick w h p e) fun r =>
      Adds C ctx w h (C.elems + 1) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.late_of_pick
  world_auto

theorem eval_query_world_World_late_of_member {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (j l row : Usize) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.late_of_member w h j l row e) fun r =>
      Adds C ctx w h 2 r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.late_of_member
  world_auto

theorem eval_query_world_World_late_of_members_loop {w : eval.query.world.World}
    {h : eval.heap.Heap} (hw : Held C ctx w h) (e : eval.query.world.Elems) (l row : Usize)
    (js : alloc.vec.Vec Usize) (hn : js.val.length ≤ C.insts) :
    Post (eval.query.world.World.late_of_members_loop w h e l row js 0#usize) fun r =>
      Adds C ctx w h (2 * C.insts) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.late_of_members_loop
  world_loop (fun x => x.2.2.2.val ≤ js.val.length ∧
    Fit C ctx w h (x.2.2.2.val * 2) x.1 x.2.1)
  rintro ⟨w1, h1, e1, j⟩ ⟨hj, hf⟩
  have hw1 := hf.caps
  simp only [eval.query.world.World.late_of_members_loop.body]
  world_auto

theorem eval_query_world_World_late_of_members {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.late_of_members w h p e) fun r =>
      Adds C ctx w h (2 * C.insts + 2) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.late_of_members
  world_auto

theorem eval_query_world_World_late_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.late_elements w h p e) fun r =>
      Adds C ctx w h (2 * C.elems + 2 * C.insts + 4) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.late_elements
  world_auto

/-- What the rules of the elements of a place with `n` reads add. -/
def elementRules (C : Caps) (n : Nat) : Nat :=
  C.lists * (2 * C.len) + n + 4 * C.insts + 3 * C.elems + 3 * C.lists + C.lists * (6 * C.len) + 8

theorem eval_query_world_World_elements {w : eval.query.world.World} {h : eval.heap.Heap}
    (hw : Held C ctx w h) (p : eval.outcome.Place) (r : eval.query.table.Rep)
    (hr : RepCap C h.cells.val r) (s : eval.query.table.IdSet) (e : eval.query.world.Elems) :
    Post (eval.query.world.World.elements w h p r s e) fun r =>
      Adds C ctx w h (elementRules C s.items.val.length) r.1 r.2.1 r.2.2.1 := by
  unfold eval.query.world.World.elements elementRules
  world_auto

end Lemma.Size
