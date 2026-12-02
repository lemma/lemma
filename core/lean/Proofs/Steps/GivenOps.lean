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

/-- The cell is small in a heap of `n` cells. -/
def CellOk (n : Nat) : eval.heap.Cell → Prop
  | .List ts => ts.val.length ≤ 2 ^ 30
  | .Keyed rs => rs.val.length ≤ 2 ^ 30
  | .Frame _ bs _ => bs.val.length ≤ n
  | _ => True

/-- A heap with at most one cell more has small cells when the new cell is small. -/
theorem gv_cellsSmall_snoc {heap heap' : eval.heap.Heap} {cell : eval.heap.Cell}
    (hcs : CellsSmall heap)
    (hshape : heap'.cells.val = heap.cells.val ∨ heap'.cells.val = heap.cells.val ++ [cell])
    (hnew : CellOk heap'.cells.val.length cell) : CellsSmall heap' := by
  have hle : heap.cells.val.length ≤ heap'.cells.val.length := by
    rcases hshape with h | h <;> rw [h]; simp
  intro c hc
  show CellOk heap'.cells.val.length c
  have hold : c ∈ heap.cells.val → CellOk heap'.cells.val.length c := by
    intro h
    have := hcs c h
    cases c <;> simp only [CellOk] <;> first | trivial | (simp only at this; omega)
  rcases hshape with h | h
  · rw [h] at hc; exact hold hc
  · rw [h] at hc
    rcases List.mem_append.mp hc with h1 | h1
    · exact hold h1
    · simp at h1; subst h1; exact hnew

/-- The path `p` and the part `s`: the cell of the heap stands for the key with the part. -/
theorem gv_path_push_small {nodes : List ir.program.Node} (hI : GvInternAt nodes) {heap : eval.heap.Heap}
    {p : Usize} {s : eval.heap.Seg} {k : Key} {g : Segment}
    (hw : WfHeap nodes heap.cells.val) (hr : heap.cells.val.length < Usize.max)
    (hp : PathRep heap.cells.val p.val k) (hs : SegRep s g) (hcs : CellsSmall heap) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.path_push heap p s = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      CellsSmall heap' ∧
      WfHeap nodes heap'.cells.val ∧ PathRep heap'.cells.val id.val (k ++ [g]) ∧
      ((∃ j : Nat, heap.cells.val[j]? = some (.PathPush p s)) → heap' = heap) := by
  unfold eval.cells.path_push
  have hlt := Lists.path_lt hp
  obtain ⟨id, heap', hint, hext, hlen, hwf, hcell, hshape, hfound⟩ :=
    hI heap (.PathPush p s) hw hr (by simp [cellParts]; exact hlt)
      (by simp [CellValid]) (by simp [CellInRange])
  exact ⟨id, heap', hint, hext, hlen, gv_cellsSmall_snoc hcs hshape (by simp [CellOk]), hwf, .push hcell (Lists.pathMono hext hp) hs, hfound⟩

/-- The path `p` and the part `s`, without the cells being small. -/
theorem gv_path_push {nodes : List ir.program.Node} (hI : GvInternAt nodes) {heap : eval.heap.Heap}
    {p : Usize} {s : eval.heap.Seg} {k : Key} {g : Segment}
    (hw : WfHeap nodes heap.cells.val) (hr : heap.cells.val.length < Usize.max)
    (hp : PathRep heap.cells.val p.val k) (hs : SegRep s g) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.path_push heap p s = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes heap'.cells.val ∧ PathRep heap'.cells.val id.val (k ++ [g]) ∧
      ((∃ j : Nat, heap.cells.val[j]? = some (.PathPush p s)) → heap' = heap) := by
  unfold eval.cells.path_push
  have hlt := Lists.path_lt hp
  obtain ⟨id, heap', hint, hext, hlen, hwf, hcell, hshape, hfound⟩ :=
    hI heap (.PathPush p s) hw hr (by simp [cellParts]; exact hlt)
      (by simp [CellValid]) (by simp [CellInRange])
  exact ⟨id, heap', hint, hext, hlen, hwf, .push hcell (Lists.pathMono hext hp) hs, hfound⟩

/-- An instance with no argument. -/
theorem gv_make_instance {nodes : List ir.program.Node} (hI : GvInternAt nodes) {heap : eval.heap.Heap}
    {d p : Usize} {dl : Nat} {k : Key}
    (hw : WfHeap nodes heap.cells.val) (hr : heap.cells.val.length < Usize.max)
    (hd : NatRep d dl) (hp : PathRep heap.cells.val p.val k) :
    ∃ (id : Usize) (heap' : eval.heap.Heap),
      eval.cells.make_instance heap d p (alloc.vec.Vec.new eval.heap.Arg) = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes heap'.cells.val ∧ InstanceRep nodes heap'.cells.val id.val (.mk dl k []) ∧
      ((∃ j : Nat, heap.cells.val[j]? = some (.Instance d p (alloc.vec.Vec.new eval.heap.Arg))) →
        heap' = heap) := by
  unfold eval.cells.make_instance
  have hlt := Lists.path_lt hp
  obtain ⟨id, heap', hint, hext, hlen, hwf, hcell, hshape, hfound⟩ :=
    hI heap (.Instance d p (alloc.vec.Vec.new eval.heap.Arg)) hw hr
      (by simp [cellParts]; exact hlt) (by simp [CellValid]) (by simp [CellInRange])
  exact ⟨id, heap', hint, hext, hlen, hwf, .mk hcell hd (Lists.pathMono hext hp) .nil, hfound⟩

/-- A frame with no binder. -/
theorem gv_make_frame {nodes : List ir.program.Node} (hI : GvInternAt nodes) {heap : eval.heap.Heap}
    {i : Usize} {o : Option Usize} {I : Instance} {ol : Option Nat}
    (hw : WfHeap nodes heap.cells.val) (hr : heap.cells.val.length < Usize.max)
    (hi : InstanceRep nodes heap.cells.val i.val I) (ho : OptNatRep o ol) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.make_frame heap i o = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes heap'.cells.val ∧ FrameRep nodes heap'.cells.val id.val (.mk I [] ol) ∧
      ((∃ j : Nat, heap.cells.val[j]? = some (.Frame i (alloc.vec.Vec.new eval.heap.Bind) o)) →
        heap' = heap) := by
  unfold eval.cells.make_frame
  have hlt := Lists.instance_lt hi
  obtain ⟨id, heap', hint, hext, hlen, hwf, hcell, hshape, hfound⟩ :=
    hI heap (.Frame i (alloc.vec.Vec.new eval.heap.Bind) o) hw hr
      (by simp [cellParts]; exact hlt) (by simp [CellValid])
      (by simp [CellInRange])
  exact ⟨id, heap', hint, hext, hlen, hwf, .mk hcell (Lists.instanceMono hext hi) .nil ho, hfound⟩

/-- `gv_make_instance` with the cells small. -/
theorem gv_make_instance_small {nodes : List ir.program.Node} (hI : GvInternAt nodes)
    {heap : eval.heap.Heap} {d p : Usize} {dl : Nat} {k : Key}
    (hw : WfHeap nodes heap.cells.val) (hr : heap.cells.val.length < Usize.max)
    (hd : NatRep d dl) (hp : PathRep heap.cells.val p.val k) :
    ∃ (id : Usize) (heap' : eval.heap.Heap),
      eval.cells.make_instance heap d p (alloc.vec.Vec.new eval.heap.Arg) = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes heap'.cells.val ∧ InstanceRep nodes heap'.cells.val id.val (.mk dl k []) ∧
      (CellsSmall heap → CellsSmall heap') := by
  unfold eval.cells.make_instance
  have hlt := Lists.path_lt hp
  obtain ⟨id, heap', hint, hext, hlen, hwf, hcell, hshape, -⟩ :=
    hI heap (.Instance d p (alloc.vec.Vec.new eval.heap.Arg)) hw hr
      (by simp [cellParts]; exact hlt) (by simp [CellValid]) (by simp [CellInRange])
  exact ⟨id, heap', hint, hext, hlen, hwf, .mk hcell hd (Lists.pathMono hext hp) .nil,
    fun hcs => gv_cellsSmall_snoc hcs hshape (by simp [CellOk])⟩

/-- `gv_make_frame` with the cells small. -/
theorem gv_make_frame_small {nodes : List ir.program.Node} (hI : GvInternAt nodes)
    {heap : eval.heap.Heap} {i : Usize} {o : Option Usize} {I : Instance} {ol : Option Nat}
    (hw : WfHeap nodes heap.cells.val) (hr : heap.cells.val.length < Usize.max)
    (hi : InstanceRep nodes heap.cells.val i.val I) (ho : OptNatRep o ol) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.make_frame heap i o = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes heap'.cells.val ∧ FrameRep nodes heap'.cells.val id.val (.mk I [] ol) ∧
      (CellsSmall heap → CellsSmall heap') := by
  unfold eval.cells.make_frame
  have hlt := Lists.instance_lt hi
  obtain ⟨id, heap', hint, hext, hlen, hwf, hcell, hshape, -⟩ :=
    hI heap (.Frame i (alloc.vec.Vec.new eval.heap.Bind) o) hw hr
      (by simp [cellParts]; exact hlt) (by simp [CellValid])
      (by simp [CellInRange])
  exact ⟨id, heap', hint, hext, hlen, hwf, .mk hcell (Lists.instanceMono hext hi) .nil ho,
    fun hcs => gv_cellsSmall_snoc hcs hshape (by simp [CellOk, alloc.vec.Vec.new])⟩

/-- `gv_path_push` with the cells small. -/
theorem gv_path_push_imp {nodes : List ir.program.Node} (hI : GvInternAt nodes)
    {heap : eval.heap.Heap} {p : Usize} {s : eval.heap.Seg} {k : Key} {g : Segment}
    (hw : WfHeap nodes heap.cells.val) (hr : heap.cells.val.length < Usize.max)
    (hp : PathRep heap.cells.val p.val k) (hs : SegRep s g) :
    ∃ (id : Usize) (heap' : eval.heap.Heap), eval.cells.path_push heap p s = .ok (id, heap') ∧
      HeapExtends heap heap' ∧ heap'.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes heap'.cells.val ∧ PathRep heap'.cells.val id.val (k ++ [g]) ∧
      (CellsSmall heap → CellsSmall heap') := by
  unfold eval.cells.path_push
  have hlt := Lists.path_lt hp
  obtain ⟨id, heap', hint, hext, hlen, hwf, hcell, hshape, -⟩ :=
    hI heap (.PathPush p s) hw hr (by simp [cellParts]; exact hlt)
      (by simp [CellValid]) (by simp [CellInRange])
  exact ⟨id, heap', hint, hext, hlen, hwf, .push hcell (Lists.pathMono hext hp) hs,
    fun hcs => gv_cellsSmall_snoc hcs hshape (by simp [CellOk])⟩

end Lemma.Link
