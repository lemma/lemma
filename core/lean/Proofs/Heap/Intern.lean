module
public import Proofs.Heap.Complete
public import Proofs.Steps.GivenIntern

/-! `Heap::find` and `Heap::intern`: the heap with a cell interned is well formed, extends the
heap, and the cell stands for what its parts stand for. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link.HeapSpec

open Lemma.Ir Lemma.Link Lemma.Link.Lists

section Swap

variable {nodes : List ir.program.Node} {cells : List eval.heap.Cell} {n i : Nat}

/-- A cell that stands for something stands for it at the id of an equal cell. -/
theorem path_swap (hsw : ∀ X, cells[n]? = some X → cells[i]? = some X) {k : Key}
    (h : PathRep cells n k) : PathRep cells i k := by
  rcases path_inv h with ⟨h0, rfl⟩ | ⟨p, s, k0, g, h0, hp, hs, rfl⟩
  · exact .nil (hsw _ h0)
  · exact .push (hsw _ h0) hp hs

theorem value_swap (hsw : ∀ X, cells[n]? = some X → cells[i]? = some X) {x : Value}
    (h : ValueRep nodes cells n x) : ValueRep nodes cells i x := by
  cases h <;> constructor <;> first | assumption | exact hsw _ ‹_›

theorem thunk_swap (hsw : ∀ X, cells[n]? = some X → cells[i]? = some X) {x : Ir.Thunk}
    (h : ThunkRep nodes cells n x) : ThunkRep nodes cells i x := by
  cases h <;> constructor <;> first | assumption | exact hsw _ ‹_›

theorem instance_swap (hsw : ∀ X, cells[n]? = some X → cells[i]? = some X) {x : Instance}
    (h : InstanceRep nodes cells n x) : InstanceRep nodes cells i x := by
  cases h
  constructor <;> first | assumption | exact hsw _ ‹_›

theorem frame_swap (hsw : ∀ X, cells[n]? = some X → cells[i]? = some X) {x : Frame}
    (h : FrameRep nodes cells n x) : FrameRep nodes cells i x := by
  cases h
  constructor <;> first | assumption | exact hsw _ ‹_›

theorem subject_swap (hsw : ∀ X, cells[n]? = some X → cells[i]? = some X) {x : Subject}
    (h : SubjectRep nodes cells n x) : SubjectRep nodes cells i x := by
  cases h
  constructor <;> first | assumption | exact hsw _ ‹_›

theorem source_swap (hsw : ∀ X, cells[n]? = some X → cells[i]? = some X) {x : Source}
    (h : SourceRep nodes cells n x) : SourceRep nodes cells i x := by
  cases h
  constructor <;> first | assumption | exact hsw _ ‹_›

end Swap


/-- The representations that the cell `cell`, added at the end of `cs`, has, are those of the id
that `intern` returns. -/
def InternReps (nodes : List ir.program.Node) (cs : List eval.heap.Cell) (cell : eval.heap.Cell)
    (heap' : eval.heap.Heap) (id : Usize) : Prop :=
  (∀ k, PathRep (cs ++ [cell]) cs.length k → PathRep heap'.cells.val id.val k) ∧
  (∀ x, ValueRep nodes (cs ++ [cell]) cs.length x → ValueRep nodes heap'.cells.val id.val x) ∧
  (∀ x, ThunkRep nodes (cs ++ [cell]) cs.length x → ThunkRep nodes heap'.cells.val id.val x) ∧
  (∀ x, InstanceRep nodes (cs ++ [cell]) cs.length x →
    InstanceRep nodes heap'.cells.val id.val x) ∧
  (∀ x, FrameRep nodes (cs ++ [cell]) cs.length x → FrameRep nodes heap'.cells.val id.val x) ∧
  (∀ x, SubjectRep nodes (cs ++ [cell]) cs.length x → SubjectRep nodes heap'.cells.val id.val x) ∧
  (∀ x, SourceRep nodes (cs ++ [cell]) cs.length x → SourceRep nodes heap'.cells.val id.val x)

open Classical in
/-- `Heap::find` of a valid cell in a heap of valid cells: the first equal cell. -/
theorem heap_find_spec (heap : eval.heap.Heap) (cell : eval.heap.Cell)
    (hva : ∀ c ∈ heap.cells.val, CellValid c) (hv : CellValid cell) :
    eval.heap.Heap.find heap cell ⦃ r =>
      r.map (·.val) = heap.cells.val.findIdx? (fun c => decide (c = cell)) ⦄ := by
  apply given_find heap cell (fun c => decide (c = cell))
  intro c hc
  have := same_cell_spec c cell (hva c hc) hv
  obtain ⟨b, hb, hq⟩ := spec_imp_exists this
  rw [hb]
  congr 1
  cases b <;> simp_all

open Classical in
/-- THE MAIN SPEC of `Heap::intern`. -/
theorem heap_intern_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (cell : eval.heap.Cell) (hwf : WfHeap nodes heap.cells.val) (hwe : WfExprs nodes)
    (hparts : ∀ j ∈ cellParts cell, j < heap.cells.val.length) (hvalid : CellValid cell)
    (hrange : CellInRange nodes.length cell) (hlen : heap.cells.val.length < Usize.max) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.heap.Heap.intern heap cell = ok (id, heap') ∧
      HeapExtends heap heap' ∧ id.val < heap'.cells.val.length ∧
      heap'.cells.val[id.val]? = some cell ∧ WfHeap nodes heap'.cells.val ∧
      InternReps nodes heap.cells.val cell heap' id := by
  have hva := hwf.2.2.2.2.2.2.2.2.2.1
  have hP : ∀ c ∈ heap.cells.val, eval.heap.same_cell c cell = ok (decide (c = cell)) := by
    intro c hc
    have := same_cell_spec c cell (hva _ _ (List.mem_iff_getElem?.mp hc).choose_spec) hvalid
    obtain ⟨b, hb, hq⟩ := spec_imp_exists this
    rw [hb]
    congr 1
    cases b <;> simp_all
  have hint := given_intern heap cell (fun c => decide (c = cell)) hP hlen
  obtain ⟨r, hr, hpost⟩ := spec_imp_exists hint
  refine ⟨r.1, r.2, by rw [hr], ?_⟩
  rcases hpost with ⟨hfind, hh⟩ | ⟨hfind, hid, hcells⟩
  · -- an equal cell is there
    rw [hh]
    obtain ⟨hi, hq, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
    have hq' : heap.cells.val[r.1.val] = cell := by simpa using hq
    have hget : heap.cells.val[r.1.val]? = some cell := by
      rw [List.getElem?_eq_getElem hi, hq']
    refine ⟨List.prefix_refl _, hi, hget, hwf, ?_⟩
    have hsw : ∀ X, (heap.cells.val ++ [cell])[heap.cells.val.length]? = some X →
        (heap.cells.val ++ [cell])[r.1.val]? = some X := by
      intro X hX
      have := new_cell hX
      rw [List.getElem?_append_left hi, hget, this]
    have hb : PartsBelow heap.cells.val := hwf.2.1
    refine ⟨fun k h => pathDown hb (path_swap hsw h) hi, fun x h => repDown hb (value_swap hsw h) hi,
      fun x h => thunkDown hb (thunk_swap hsw h) hi, fun x h => instanceDown hb (instance_swap hsw h) hi,
      fun x h => frameDown hb (frame_swap hsw h) hi, fun x h => subjectDown hb (subject_swap hsw h) hi,
      fun x h => sourceDown hb (source_swap hsw h) hi⟩
  · -- the cell is added
    have hnone : ∀ j, j < heap.cells.val.length → heap.cells.val[j]? ≠ some cell := by
      intro j hj hjc
      have := (List.findIdx?_eq_none_iff.mp hfind) cell (List.mem_of_getElem? hjc)
      simp at this
    have hcl : (heap.cells.val ++ [cell]).length = heap.cells.val.length + 1 := by simp
    have hn : ∀ j, j < heap.cells.val.length → ¬ ((heap.cells.val)[j]? = some cell) := hnone
    have hwf' : WfHeap nodes (heap.cells.val ++ [cell]) :=
      wf_push hwf hparts hvalid hrange
        (fun j k hj h1 h2 => hn j hj (path_complete hwf hparts h1 hj h2))
        (fun j v hj h1 h2 => hn j hj (value_complete hwf hparts h1 hj h2))
        (fun j v hj h1 h2 => hn j hj (thunk_complete hwf hwe hparts h1 hj h2))
        (fun j v hj h1 h2 => hn j hj (instance_complete hwf hparts h1 hj h2))
        (fun j v hj h1 h2 => hn j hj (frame_complete hwf hwe hparts h1 hj h2))
        (fun j v hj h1 h2 => hn j hj (subject_complete hwf hwe hparts h1 hj h2))
        (fun j v hj h1 h2 => hn j hj (source_complete hwf hparts h1 hj h2))
    have hid' : r.1.val = heap.cells.val.length := hid
    refine ⟨?_, by rw [hcells, hcl]; omega, by rw [hcells, hid']; simp, by rw [hcells]; exact hwf', ?_⟩
    · show heap.cells.val <+: r.2.cells.val
      rw [hcells]
      exact List.prefix_append _ _
    · unfold InternReps
      rw [hcells, hid']
      exact ⟨fun k h => h, fun x h => h, fun x h => h, fun x h => h, fun x h => h, fun x h => h,
        fun x h => h⟩

end Lemma.Link.HeapSpec
