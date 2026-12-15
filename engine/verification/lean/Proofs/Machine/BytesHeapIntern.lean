module
public import Proofs.Machine.BytesHeapPlace
public import Proofs.Machine.BytesHeapGrow

/-! The terminal heap supplies room for the append-only stores. The index
is replaced, so its bound comes separately from the half-full test. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.heap

namespace Lemma.Machine.GlobalBytes

def InternPath (h : Heap) (d : Draft) (i : Usize) (hv : Heap) :=
  h.intern d = ok (i,hv) ∧
  ((h.find d = ok (some i) ∧ hv = h) ∨
    (h.find d = ok none ∧ DraftFits d ∧ ∃ before c placed,
      IndexChange h before ∧ before.place d = ok (c,placed) ∧ PlacePath before placed d ∧
      placed.cells = h.cells ∧ placed.cells.push c = ok hv.cells ∧
      hv.cells.val.length = h.cells.val.length+1 ∧ PushRoom hv.cells.val.length cellBytes ∧
      ∃ hash k tag, hash_draft d = ok hash ∧ empty_slot placed.index.slots.deref hash = ok k ∧
        i + 1#usize = ok tag ∧ hv.index.slots = placed.index.slots.set k tag))

/-- A scalar placement can discharge the payload obligation directly.
It still pays for the actual cell push and any index rebuild. -/
theorem internPathOf {h hv : Heap} {d i} (call : h.intern d = ok (i,hv))
    (fitCells : VecFits hv.cells.val.length cellBytes)
    (payload : (StoreBytes hv ∧ ShapeSpace d) ∨
      ∀ {before : Heap} {c placed}, before.place d = ok (c,placed) → PlacePath before placed d) :
    InternPath h d i hv := by
  refine ⟨call,?_⟩
  rcases Replay.intern_ok_shape call with hit | ⟨miss,len,fit⟩
  · exact .inl hit
  have cap : h.cells.val.length+1 ≤ 2^56 := by
    have := fitCells
    unfold VecFits cellBytes isizeMax at this
    omega
  unfold Heap.intern at call
  obtain ⟨half,div,hv'⟩ := UScalar.div_spec (alloc.vec.Vec.len h.index.slots) (y := 2#usize) (by simp)
  simp only [miss,bind_ok,div] at call
  obtain ⟨n,inc,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨before,choose,call⟩ := (bind_eq_ok ..).mp call
  have size : n.val = h.cells.val.length+1 := by simpa using (usize_add_eq_ok.mp inc).2
  have halfVal : half.val = h.index.slots.val.length/2 := by simpa using hv'
  have change : IndexChange h before ∧ before.cells = h.cells := by
    split at choose
    · rename_i gt
      have more : half.val < n.val := gt
      exact ⟨.inr ⟨by omega,choose,rebuildPath (by omega) cap choose⟩,Replay.grow_ok_cells choose⟩
    · rename_i le
      have small : ¬ half.val < n.val := le
      cases Result.ok_injective choose
      exact ⟨.inl ⟨by omega,rfl⟩,rfl⟩
  obtain ⟨⟨c,placed⟩,make,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨hash,hashEq,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨cells,push,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨id,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨k,slot,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨tag,add,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨x,back⟩,edit,call⟩ := (bind_eq_ok ..).mp call
  rw [alloc.vec.Vec.index_mut_slice_index,alloc.vec.Vec.index_mut_usize] at edit
  obtain ⟨old,-,edit⟩ := (bind_eq_ok ..).mp edit
  cases Result.ok_injective edit
  cases Result.ok_injective call
  have path : PlacePath before placed d := by
    rcases payload with ⟨room,space⟩ | direct
    case inr => exact direct make
    apply placePath make space
    have earlier : placed.cells.val.length ≤ cells.val.length := by simp [Replay.vec_push_ok_val push]
    exact ⟨VecFits.mono room.cells earlier le_rfl,room.ids,room.words,room.dims,room.rows,room.args,
      room.enclosings,room.types⟩
  exact .inr ⟨miss,fit,before,c,placed,change.1,make,path,
    (Replay.place_ok_cells make).trans change.2,push,len,pushRoom fitCells (by decide),
    hash,k,tag,hashEq,slot,add,rfl⟩

theorem internPath {h hv : Heap} {d i} (call : h.intern d = ok (i,hv))
    (room : StoreBytes hv) (space : ShapeSpace d) : InternPath h d i hv := by
  exact internPathOf call room.cells (.inl ⟨room,space⟩)

/-- All intern results in the prefix, including results before later
slot replacements. Only a Shape draft needs the represented type bound. -/
def InternCover (last : Heap) :=
  ∀ {h : Heap} {d i hv}, h.intern d = ok (i,hv) → HeapExtends hv last →
    ShapeSpace d → InternPath h d i hv

theorem internCover {last} (bytes : HeapBytes last) : InternCover last :=
  fun call ext => internPath call (storePrefix ext bytes)

end Lemma.Machine.GlobalBytes
