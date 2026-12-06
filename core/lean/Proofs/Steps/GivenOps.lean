module
public import Proofs.Steps.GivenMemo
public import Proofs.Machine.Intern

/-! Package S2: the functions of `cells.rs` that add a cell to the heap, from the specification of
`Heap::intern` (`GvInternAt`): each ends, adds at most one cell, keeps the heap well formed, and gives
an id that stands for what it should. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Lemma.Machine

theorem gv_vec_new_val {α : Type} : (alloc.vec.Vec.new α).val = [] := rfl

/-- The cell is small (`CellsSmall`): a list or a table has at most `2^30` entries. -/
def CellOk : eval.heap.Cell → Prop
  | .List s => s.len.val ≤ 2 ^ 30
  | .Keyed s _ => s.len.val ≤ 2 ^ 30
  | _ => True

/-- A heap with at most one cell more has small cells when the new cell is small. -/
theorem gv_cellsSmall_snoc {heap heap' : eval.heap.Heap} {cell : eval.heap.Cell}
    (hcs : CellsSmall heap)
    (hshape : heap'.cells.val = heap.cells.val ∨ heap'.cells.val = heap.cells.val ++ [cell])
    (hnew : CellOk cell) : CellsSmall heap' := by
  intro c hc
  show CellOk c
  rcases hshape with h | h
  · rw [h] at hc; exact hcs c hc
  · rw [h] at hc
    rcases List.mem_append.mp hc with h1 | h1
    · exact hcs c h1
    · simp at h1; subst h1; exact hnew

/-- The path `p` and the part `s`: the cell of the heap stands for the key with the part. -/
theorem gv_path_push_small {nodes : List ir.program.Node} (hI : GvInternAt nodes) {heap : eval.heap.Heap}
    {p : Usize} {s : eval.heap.Seg} {k : Key} {g : Segment}
    (hw : WfHeap nodes heap) (hr : heap.cells.val.length + 2 ≤ Usize.max)
    (hp : PathRep heap p.val k) (hs : SegRep s g) (hcs : CellsSmall heap) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.path_push heap p s = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      CellsSmall heap' ∧
      WfHeap nodes heap' ∧ PathRep heap' id.val (k ++ [g]) ∧
      ((∃ j : Nat, heap.cells.val[j]? = some (.PathPush p s)) → heap' = heap) := by
  unfold eval.cells.path_push
  obtain ⟨id, heap', hint, hext, hlen, hwf, ⟨c, hc, hv⟩, hcase, hfound⟩ :=
    hI heap (.PathPush p s) hw hr (by simp [HeapSpec.draftParts]; exact Lists.path_lt hp)
      (by simp [HeapSpec.DraftValid]) (by simp [HeapSpec.DraftInRange])
      (by simp [HeapSpec.KeysFit])
  refine ⟨id, heap', hint, hext, hlen,
    HeapSpec.cellsSmall_intern hcs (by simp [HeapSpec.DraftSmall]) ⟨c, hc, hv⟩ hcase, hwf,
    (HeapSpec.pathRep_iff_view hc hv).mpr ⟨k, g, rfl, Lists.pathMono hext hp, hs⟩, ?_⟩
  rintro ⟨j, hj⟩
  exact hfound ⟨j, _, hj, (HeapSpec.view_eq_ok_iff _ _ _).mpr (by simp [HeapSpec.CellDraft])⟩

/-- The path `p` and the part `s`, without the cells being small. -/
theorem gv_path_push {nodes : List ir.program.Node} (hI : GvInternAt nodes) {heap : eval.heap.Heap}
    {p : Usize} {s : eval.heap.Seg} {k : Key} {g : Segment}
    (hw : WfHeap nodes heap) (hr : heap.cells.val.length + 2 ≤ Usize.max)
    (hp : PathRep heap p.val k) (hs : SegRep s g) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.path_push heap p s = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes heap' ∧ PathRep heap' id.val (k ++ [g]) ∧
      ((∃ j : Nat, heap.cells.val[j]? = some (.PathPush p s)) → heap' = heap) := by
  unfold eval.cells.path_push
  obtain ⟨id, heap', hint, hext, hlen, hwf, ⟨c, hc, hv⟩, -, hfound⟩ :=
    hI heap (.PathPush p s) hw hr (by simp [HeapSpec.draftParts]; exact Lists.path_lt hp)
      (by simp [HeapSpec.DraftValid]) (by simp [HeapSpec.DraftInRange])
      (by simp [HeapSpec.KeysFit])
  refine ⟨id, heap', hint, hext, hlen, hwf,
    (HeapSpec.pathRep_iff_view hc hv).mpr ⟨k, g, rfl, Lists.pathMono hext hp, hs⟩, ?_⟩
  rintro ⟨j, hj⟩
  exact hfound ⟨j, _, hj, (HeapSpec.view_eq_ok_iff _ _ _).mpr (by simp [HeapSpec.CellDraft])⟩

/-- An instance with no argument. -/
theorem gv_make_instance {nodes : List ir.program.Node} (hI : GvInternAt nodes) {heap : eval.heap.Heap}
    {d p : Usize} {dl : Nat} {k : Key}
    (hw : WfHeap nodes heap) (hr : heap.cells.val.length + 2 ≤ Usize.max)
    (hd : NatRep d dl) (hp : PathRep heap p.val k) :
    ∃ (id : Usize) (heap' : eval.heap.Heap),
      eval.cells.make_instance heap d p (alloc.vec.Vec.new eval.heap.Arg) = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes heap' ∧ InstanceRep nodes heap' id.val (.mk dl k []) ∧
      (CellsSmall heap → CellsSmall heap') ∧
      ((∃ (j : Nat) (c : eval.heap.Cell), heap.cells.val[j]? = some c ∧
        eval.heap.view heap c = .ok (.Instance d p (alloc.vec.Vec.new eval.heap.Arg).deref)) →
        heap' = heap) := by
  unfold eval.cells.make_instance
  obtain ⟨id, heap', hint, hext, hlen, hwf, ⟨c, hc, hv⟩, hcase, hfound⟩ :=
    hI heap (.Instance d p (alloc.vec.Vec.new eval.heap.Arg).deref) hw hr
      (by simp [HeapSpec.draftParts, alloc.vec.Vec.deref]; exact Lists.path_lt hp)
      (by simp [HeapSpec.DraftValid]) (by simp [HeapSpec.DraftInRange])
      (by simp [HeapSpec.KeysFit])
  refine ⟨id, heap', hint, hext, hlen, hwf,
    (HeapSpec.instanceRep_iff_view hc hv).mpr ⟨hd, Lists.pathMono hext hp, ?_⟩,
    fun hcs => HeapSpec.cellsSmall_intern hcs (by simp [HeapSpec.DraftSmall]) ⟨c, hc, hv⟩ hcase,
    hfound⟩
  exact .nil

/-- A frame with no binder. -/
theorem gv_make_frame {nodes : List ir.program.Node} (hI : GvInternAt nodes) {heap : eval.heap.Heap}
    {i : Usize} {o : Option Usize} {I : Instance} {ol : Option Nat}
    (hw : WfHeap nodes heap) (hr : heap.cells.val.length + 2 ≤ Usize.max)
    (hi : InstanceRep nodes heap i.val I) (ho : OptNatRep o ol) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.make_frame heap i o = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes heap' ∧ FrameRep nodes heap' id.val (.mk I [] ol) ∧
      (CellsSmall heap → CellsSmall heap') ∧
      ((∃ j : Nat, heap.cells.val[j]? = some (.FrameRoot i o)) → heap' = heap) := by
  unfold eval.cells.make_frame
  obtain ⟨id, heap', hint, hext, hlen, hwf, ⟨c, hc, hv⟩, hcase, hfound⟩ :=
    hI heap (.FrameRoot i o) hw hr
      (by simp [HeapSpec.draftParts]; exact Lists.instance_lt hi)
      (by simp [HeapSpec.DraftValid]) (by simp [HeapSpec.DraftInRange])
      (by simp [HeapSpec.KeysFit])
  refine ⟨id, heap', hint, hext, hlen, hwf,
    (HeapSpec.frameRep_iff_view hc hv).mpr ⟨Lists.instanceMono hext hi, ho⟩,
    fun hcs => HeapSpec.cellsSmall_intern hcs (by simp [HeapSpec.DraftSmall]) ⟨c, hc, hv⟩ hcase, ?_⟩
  rintro ⟨j, hj⟩
  exact hfound ⟨j, _, hj, (HeapSpec.view_eq_ok_iff _ _ _).mpr (by simp [HeapSpec.CellDraft])⟩

/-- `gv_make_instance` with the cells small. -/
theorem gv_make_instance_small {nodes : List ir.program.Node} (hI : GvInternAt nodes)
    {heap : eval.heap.Heap} {d p : Usize} {dl : Nat} {k : Key}
    (hw : WfHeap nodes heap) (hr : heap.cells.val.length + 2 ≤ Usize.max)
    (hd : NatRep d dl) (hp : PathRep heap p.val k) :
    ∃ (id : Usize) (heap' : eval.heap.Heap),
      eval.cells.make_instance heap d p (alloc.vec.Vec.new eval.heap.Arg) = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes heap' ∧ InstanceRep nodes heap' id.val (.mk dl k []) ∧
      (CellsSmall heap → CellsSmall heap') := by
  obtain ⟨id, heap', hint, hext, hlen, hwf, hrep, hsm, -⟩ := gv_make_instance hI hw hr hd hp
  exact ⟨id, heap', hint, hext, hlen, hwf, hrep, hsm⟩

/-- `gv_make_frame` with the cells small. -/
theorem gv_make_frame_small {nodes : List ir.program.Node} (hI : GvInternAt nodes)
    {heap : eval.heap.Heap} {i : Usize} {o : Option Usize} {I : Instance} {ol : Option Nat}
    (hw : WfHeap nodes heap) (hr : heap.cells.val.length + 2 ≤ Usize.max)
    (hi : InstanceRep nodes heap i.val I) (ho : OptNatRep o ol) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.make_frame heap i o = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes heap' ∧ FrameRep nodes heap' id.val (.mk I [] ol) ∧
      (CellsSmall heap → CellsSmall heap') := by
  obtain ⟨id, heap', hint, hext, hlen, hwf, hrep, hsm, -⟩ := gv_make_frame hI hw hr hi ho
  exact ⟨id, heap', hint, hext, hlen, hwf, hrep, hsm⟩

/-- `gv_path_push` with the cells small. -/
theorem gv_path_push_imp {nodes : List ir.program.Node} (hI : GvInternAt nodes)
    {heap : eval.heap.Heap} {p : Usize} {s : eval.heap.Seg} {k : Key} {g : Segment}
    (hw : WfHeap nodes heap) (hr : heap.cells.val.length + 2 ≤ Usize.max)
    (hp : PathRep heap p.val k) (hs : SegRep s g) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.path_push heap p s = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes heap' ∧ PathRep heap' id.val (k ++ [g]) ∧
      (CellsSmall heap → CellsSmall heap') := by
  unfold eval.cells.path_push
  obtain ⟨id, heap', hint, hext, hlen, hwf, ⟨c, hc, hv⟩, hcase, -⟩ :=
    hI heap (.PathPush p s) hw hr (by simp [HeapSpec.draftParts]; exact Lists.path_lt hp)
      (by simp [HeapSpec.DraftValid]) (by simp [HeapSpec.DraftInRange])
      (by simp [HeapSpec.KeysFit])
  exact ⟨id, heap', hint, hext, hlen, hwf,
    (HeapSpec.pathRep_iff_view hc hv).mpr ⟨k, g, rfl, Lists.pathMono hext hp, hs⟩,
    fun hcs => HeapSpec.cellsSmall_intern hcs (by simp [HeapSpec.DraftSmall]) ⟨c, hc, hv⟩ hcase⟩

end Lemma.Link
