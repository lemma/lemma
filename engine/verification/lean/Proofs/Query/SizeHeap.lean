module

public import Proofs.Query.SizeSets
public import Proofs.Heap.Index
public import Proofs.Steps.ListsElement

/-! The cells that a function of the heap adds (`heap.rs`, `cells.rs`): interning adds at most one
cell, after those there are. -/

@[expose] public section

open Aeneas Aeneas.Std Lemma.Proofs

namespace Lemma.Size

/-- The steps of a program, with the facts of each call on their own. -/
macro "size_walk" : tactic => `(tactic| repeat' (post_step <;>
  (try dsimp only [uncurry] at *) <;>
  (try simp only [Adds, onErr_ok, onErr_err, onStop_ok, onStop_err, onOk_ok, onOk_err, onSome_some,
    onSome_none, stopOf_stop,
    stopOf_need, Lemma.Proofs.deref_val] at *) <;>
  (try casesm* _ ∧ _, Grew _ _ _, Fit _ _ _ _ _ _ _)))

/-- The arithmetic of what a world and a heap hold. -/
macro "size_arith" : tactic => `(tactic|
  ((try simp only [held, Full, vec_new, Lemma.Proofs.deref_val, List.length_append, List.length_cons, List.length_nil] at *) <;>
    first | omega | scalar_tac))

/-- The sets of global reads that a world keeps are those of the world before. -/
macro "globals_chain" : tactic => `(tactic|
  (show (_ : eval.table.KeyTable) = _; first | rfl | assumption | (simp only [*]; done)))

/-- Closes what is left of a program from the facts of its calls, as far as it can. -/
macro "size_done" : tactic => `(tactic|
  repeat' (first
    | trivial
    | (refine StopOf.mono (by assumption) fun _ => ?_)
    | assumption
    | prefix_chain
    | globals_chain
    | (refine And.intro ?_ ?_)
    | (refine Grew.mk ?_ ?_)
    | (refine Fit.mk ?_ ?_ ?_ ?_ ?_)
    | (size_arith; done)))

/-- The steps of a program, and what is left of it closed as far as it can. -/
macro "size_auto" : tactic => `(tactic| (size_walk; all_goals size_done))

theorem eval_heap_Heap_put_number (h : eval.heap.Heap) (x : eval.heap.NumberDraft) :
    Post (eval.heap.Heap.put_number h x) fun r => r.2.cells = h.cells := by
  unfold eval.heap.Heap.put_number
  size_auto

theorem eval_heap_Heap_put_measure (h : eval.heap.Heap) (x : eval.heap.MeasDraft) :
    Post (eval.heap.Heap.put_measure h x) fun r => r.2.cells = h.cells := by
  unfold eval.heap.Heap.put_measure
  size_auto

theorem eval_heap_Heap_put_req (h : eval.heap.Heap) (x : eval.heap.ReqDraft) :
    Post (eval.heap.Heap.put_req h x) fun r => r.2.cells = h.cells := by
  unfold eval.heap.Heap.put_req
  size_auto

theorem eval_heap_put {T : Type} (c : core.marker.Copy T) (v : alloc.vec.Vec (alloc.vec.Vec T))
    (a b : Slice T) :
    Post (eval.heap.put c v a b) fun r => r.1.len.val = a.val.length + b.val.length := by
  unfold eval.heap.put
  size_walk
  all_goals size_arith

theorem eval_heap_Heap_place (h : eval.heap.Heap) (d : eval.heap.Draft) :
    Post (eval.heap.Heap.place h d) fun r => r.2.cells = h.cells ∧
      ∀ ts, d = .List ts → cellLen r.1 = ts.val.length := by
  unfold eval.heap.Heap.place
  size_walk
  all_goals try (constructor <;> simp_all; done)
  rename_i hl
  refine ⟨trivial, ?_⟩
  rintro _ ⟨⟩
  simpa [cellLen, Array.to_slice, Array.empty] using hl

theorem eval_heap_Heap_grow (h : eval.heap.Heap) :
    Post (eval.heap.Heap.grow h) fun r => r.cells = h.cells := by
  exact post_iff.mpr fun _ call => Lemma.Link.HeapSpec.grow_cells call

theorem eval_heap_Heap_intern (h : eval.heap.Heap) (d : eval.heap.Draft) :
    Post (eval.heap.Heap.intern h d) fun r => Grew h 1 r.2 := by
  unfold eval.heap.Heap.intern eval.heap.Heap.insert_new eval.heap.Heap.publish
  size_walk
  · rename_i g hg c p hp _ _ _ v hv _ _ _ _ _ _ _ _ _
    rw [hp, hg] at hv
    exact ⟨⟨[c], by simp [hv]⟩, by simp [hv]⟩
  · rename_i c p hp _ _ _ v hv _ _ _ _ _ _ _ _ _
    rw [hp] at hv
    exact ⟨⟨[c], by simp [hv]⟩, by simp [hv]⟩
  · exact (Grew.refl _).mono (Nat.zero_le _)

theorem eval_cells_frame_extend (h : eval.heap.Heap) (f o t j : Usize) :
    Post (eval.cells.frame_extend h f o t j) fun r => Grew h 1 r.2 := by
  unfold eval.cells.frame_extend eval.cells.frame_parts
  size_auto

theorem eval_cells_thunk_pending (h : eval.heap.Heap) (e f : Usize) :
    Post (eval.cells.thunk_pending h e f) fun r => Grew h 1 r.2 := by
  unfold eval.cells.thunk_pending
  size_auto

theorem eval_cells_thunk_ready (h : eval.heap.Heap) (v : Usize) :
    Post (eval.cells.thunk_ready h v) fun r => Grew h 1 r.2 := by
  unfold eval.cells.thunk_ready
  size_auto

theorem eval_cells_value_inst (h : eval.heap.Heap) (i : Usize) :
    Post (eval.cells.value_inst h i) fun r => Grew h 1 r.2 := by
  unfold eval.cells.value_inst
  size_auto

theorem eval_cells_value_bool (h : eval.heap.Heap) (b : Bool) :
    Post (eval.cells.value_bool h b) fun r => Grew h 1 r.2 := by
  unfold eval.cells.value_bool
  size_auto

theorem eval_cells_path_push (h : eval.heap.Heap) (p : Usize) (s : eval.heap.Seg) :
    Post (eval.cells.path_push h p s) fun r => Grew h 1 r.2 := by
  unfold eval.cells.path_push
  size_auto

theorem eval_cells_make_frame (h : eval.heap.Heap) (i : Usize) (o : Option Usize) :
    Post (eval.cells.make_frame h i o) fun r => Grew h 1 r.2 := by
  unfold eval.cells.make_frame
  size_auto

theorem eval_cells_make_instance (h : eval.heap.Heap) (d p : Usize)
    (a : alloc.vec.Vec eval.heap.Arg) :
    Post (eval.cells.make_instance h d p a) fun r => Grew h 1 r.2 := by
  unfold eval.cells.make_instance
  size_auto

theorem eval_cells_member_place (h : eval.heap.Heap) (i l e : Usize) :
    Post (eval.cells.member_place h i l e) fun r => Grew h 1 r.2 := by
  unfold eval.cells.member_place
  size_auto

theorem eval_reads_element_place (h : eval.heap.Heap) (o f t j e : Usize) :
    Post (eval.reads.element_place h o f t j e) fun r => Grew h 1 r.2 := by
  unfold eval.reads.element_place
  size_auto

theorem eval_query_astep_row_path (h : eval.heap.Heap) :
    Post (eval.query.astep.row_path h) fun r => Grew h 1 r.2 := by
  unfold eval.query.astep.row_path
  size_auto

theorem eval_keyed_key_place (ctx : eval.context.Ctx) (h : eval.heap.Heap) (i m : Usize) :
    Post (eval.keyed.key_place ctx h i m) fun r => Grew h 1 r.2 := by
  unfold eval.keyed.key_place eval.keyed.try_key_place
  simp only [plan.occurrences.Direct.Insts.Lemma_irEvalCellsFrameBuffer.frame,
    Std.bind_assoc,uncurry,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  size_auto

theorem eval_cells_element (h : eval.heap.Heap) (v k : Usize) :
    Post (eval.cells.element h v k) fun r => Grew h 2 r.2 := by
  rw [Lemma.Link.Lists.element_eq]
  size_auto

theorem eval_outcomes_subject (ctx : eval.context.Ctx) (h : eval.heap.Heap) (f : Usize) :
    Post (eval.outcomes.subject ctx h f) fun r => Grew h 1 r.2 := by
  unfold eval.outcomes.subject
  size_auto

theorem eval_outcomes_source (ctx : eval.context.Ctx) (h : eval.heap.Heap) (f : Usize)
    (q : eval.heap.Requirement) :
    Post (eval.outcomes.source ctx h f q) fun r => Grew h 2 r.2 := by
  unfold eval.outcomes.source
  size_auto

theorem eval_outcomes_raise (ctx : eval.context.Ctx) (h : eval.heap.Heap) (f : Usize)
    (q : eval.heap.Requirement) :
    Post (eval.outcomes.raise ctx h f q) fun r =>
      Grew h 3 r.2 ∧ ∀ v, .Val v ≠ r.1 := by
  unfold eval.outcomes.raise
  size_walk
  exact ⟨by size_done, by simp⟩

theorem eval_cells_list_len (h : eval.heap.Heap) (v : Usize) :
    Post (eval.cells.list_len h v) fun r => ∀ n, r = some n → n.val = listLen h.cells.val v.val := by
  unfold eval.cells.list_len
  size_walk
  all_goals simp_all [listLen, cellLen]

end Lemma.Size
