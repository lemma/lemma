module
public import Proofs.Query.RustCanonWalk
public import Proofs.Query.RustCanonPath
public import Proofs.Steps.GivenOps

/-! Part RN of goal 5: `canonicalize` keeps the heap small (`CellsSmall`). The functions of
`engine/src/core/eval/query/canon.rs` and `cells.rs` that add cells in `canonicalize` each keep it:
`path_of` and `zero_to_one` add cells of keys only (`cellsSmall_of_paths`), `make_instance` with no
arguments adds an instance with no arguments (`gv_make_instance_small`), and `Renamer::cell` and
`Renamer::place` intern renamed drafts, whose lists, tables, texts, dimensions and arguments are as
long as those of the cell they rename (`draftSmall_renamed`, in the posts of `cell_spec` and
`place_spec`). `all_below` adds no cell. With the heap small, the room of each cell of the walks of
the renamer comes from a 64-bit `usize` (`kidsFit_of_small`). -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs Lemma.Link.HeapSpec

namespace Lemma.Link.QueryCanon

open Lemma.Link Lemma.Ir Lemma.Ir.Ren Lemma.Ir.Demand

/-- `path_of` keeps the heap small. -/
theorem path_of_small_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (segs : Slice eval.heap.Seg) (k : Key)
    (hs : List.Forall₂ SegRep segs.val k)
    (hroom : heap.cells.val.length + segs.val.length < Usize.max) :
    eval.query.canon.path_of heap segs ⦃ r => HeapExtends heap r.2 ∧
      WfHeap nodes r.2 ∧ PathRep r.2 r.1.val k ∧
      r.2.cells.val.length ≤ heap.cells.val.length + segs.val.length ∧
      (CellsSmall heap → CellsSmall r.2) ⦄ :=
  spec_mono (path_of_kids_spec heap hw segs k hs hroom) fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, cellsSmall_of_paths h.1 h.2.2.2.2⟩

/-- `zero_to_one` keeps the heap small. -/
theorem zero_to_one_small_spec {nodes : List ir.program.Node} (heap : eval.heap.Heap)
    (hw : WfHeap nodes heap) (path : Usize) (k : Key) (hp : PathRep heap path.val k)
    (hroom : heap.cells.val.length + k.length < Usize.max) :
    eval.query.canon.zero_to_one heap path ⦃ r => HeapExtends heap r.2 ∧ WfHeap nodes r.2 ∧
      PathRep r.2 r.1.val (k.map zeroToOne) ∧
      r.2.cells.val.length ≤ heap.cells.val.length + k.length ∧
      (CellsSmall heap → CellsSmall r.2) ⦄ :=
  spec_mono (zero_to_one_kids_spec heap hw path k hp hroom) fun _ h =>
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, cellsSmall_of_paths h.1 h.2.2.2.2⟩

/-- `make_instance` with no arguments keeps the heap small. -/
theorem make_instance_small_spec {nodes : List ir.program.Node} (hwe : WfExprs nodes)
    {heap : eval.heap.Heap} {d p : Usize} {dl : Nat} {k : Key}
    (hw : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hd : NatRep d dl) (hp : PathRep heap p.val k) :
    eval.cells.make_instance heap d p (alloc.vec.Vec.new eval.heap.Arg) ⦃ r =>
      HeapExtends heap r.2 ∧ r.2.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes r.2 ∧ InstanceRep nodes r.2 r.1.val (.mk dl k []) ∧
      (CellsSmall heap → CellsSmall r.2) ⦄ := by
  obtain ⟨id, heap', e, hext, hlen, hwf, hrep, hsm⟩ :=
    gv_make_instance_small (Lemma.Machine.gvInternAt_of hwe) hw hroom hd hp
  rw [e, spec_ok]
  exact ⟨hext, hlen, hwf, hrep, hsm⟩

/-- **`make_instance` with no arguments, route B**: as `make_instance_small_spec`, and the cell it
adds, if any, is the one it returns (the instance `(d, k)`, hash-consed: making it again adds no
cell), holding one cell (its key). -/
theorem make_instance_new_spec {nodes : List ir.program.Node} (hwe : WfExprs nodes)
    {heap : eval.heap.Heap} {d p : Usize} {dl : Nat} {k : Key}
    (hw : WfHeap nodes heap) (hroom : heap.cells.val.length + 2 ≤ Usize.max)
    (hd : NatRep d dl) (hp : PathRep heap p.val k) :
    eval.cells.make_instance heap d p (alloc.vec.Vec.new eval.heap.Arg) ⦃ r =>
      HeapExtends heap r.2 ∧ r.2.cells.val.length ≤ heap.cells.val.length + 1 ∧
      WfHeap nodes r.2 ∧ InstanceRep nodes r.2 r.1.val (.mk dl k []) ∧
      (CellsSmall heap → CellsSmall r.2) ∧
      (∀ (q : Nat) (c : eval.heap.Cell), heap.cells.val.length ≤ q → r.2.cells.val[q]? = some c →
        q = r.1.val) ∧ NewKidsLe heap r.2 1 ⦄ := by
  obtain ⟨res, hres, hpost⟩ := spec_imp_exists (make_instance_small_spec hwe hw hroom hd hp)
  have h2 : eval.cells.make_instance heap d p (alloc.vec.Vec.new eval.heap.Arg) ⦃ r =>
      (∀ (q : Nat) (c : eval.heap.Cell), heap.cells.val.length ≤ q → r.2.cells.val[q]? = some c →
        q = r.1.val) ∧ NewKidsLe heap r.2 1 ⦄ := by
    unfold eval.cells.make_instance
    obtain ⟨id, heap', hint, -, -, -, ⟨c, hc, hv⟩, -, hcase⟩ := heap_intern_spec heap
      (.Instance d p (alloc.vec.Vec.new eval.heap.Arg).deref) hw
      (fun h => by simp [NeedsExprs] at h) hroom (by simp [DraftValid])
      (by simp [draftParts, alloc.vec.Vec.deref]; exact hp.lt) (by simp [DraftInRange])
      (by simp [KeysFit])
    rw [hint, spec_ok]
    refine ⟨fun q c' hq hc' => ?_, ?_⟩
    · dsimp only at hc'
      have hql := (List.getElem?_eq_some_iff.mp hc').1
      rcases hcase with rfl | ⟨c0, hcells, hid⟩
      · omega
      · rw [hcells] at hql
        simp at hql
        show q = id.val
        omega
    · have hb := newKidsLe_intern hc hv hcase
      have h1 : (draftParts (.Instance d p (alloc.vec.Vec.new eval.heap.Arg).deref)).length = 1 := by
        simp [draftParts, alloc.vec.Vec.deref, alloc.vec.Vec.new]
      rwa [h1] at hb
  rw [hres, spec_ok] at h2 ⊢
  exact ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2.1, hpost.2.2.2.2, h2.1, h2.2⟩

end Lemma.Link.QueryCanon
