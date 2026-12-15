module
public import Proofs.Machine.Has
public import Proofs.Machine.IdStacks

/-! Package M3 (the sweep scan): reads of vectors. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Machine

open Lemma.Link Lemma.Link.Lists Lemma.Ir

theorem scan_deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

theorem scan_vec_index_ok {T : Type} (v : alloc.vec.Vec T) (i : Usize) (x : T)
    (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]

end Lemma.Machine
