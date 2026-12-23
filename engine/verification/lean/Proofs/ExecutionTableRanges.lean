module
public import Proofs.ExecutionMeasureRanges
public import Proofs.Heap.InternKeyed

/-! A fresh table has two independently chunked columns. Neither is
visible until the lookup and the heap have both reserved their space. -/

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution
open Lemma.eval

variable {M T : Type} {host : storage.Storage M} {s t : M} {a b : Nat}

def attachColumn (column : alloc.vec.Vec (alloc.vec.Vec T))
    (buffer : Option (alloc.vec.Vec T)) : Result (alloc.vec.Vec (alloc.vec.Vec T)) :=
  match buffer with
  | none => ok column
  | some row => column.push row

theorem ChunkReady.column {chunks buffer} (xs : Slice T) (copy : core.marker.Copy T)
    (ready : ChunkReady host s chunks xs.len a b t buffer)
    (room : chunks.val.length < Usize.max) :
    ∃ prepared, attachColumn chunks buffer = ok prepared ∧
      heap.put copy prepared xs (Array.to_slice (Std.Array.empty T)) =
      heap.put copy chunks xs (Array.to_slice (Std.Array.empty T)) := by
  cases ready with
  | keep => exact ⟨_,rfl,rfl⟩
  | add fresh =>
    obtain ⟨v,push,-⟩ := spec_imp_exists (alloc.vec.Vec.push_spec chunks (alloc.vec.Vec.new T) room)
    exact ⟨v,push,fresh_same copy (by simp) fresh room push⟩

/-- Writing the registry before the cell changes neither payload span,
the cell id nor the cell's hash slot. -/
theorem insert_table_registry {h out : heap.Heap} {id : Usize}
    {rows : Slice heap.Row} {fields : Slice Usize}
    (insert : h.insert_new (.Keyed rows fields) = ok (id,out))
    (registry : table.KeyTable) (indexes : alloc.vec.Vec keyed.KeyedIndex)
    {rs vs}
    (sameRows : heap.put heap.Row.Insts.CoreMarkerCopy rs rows (Array.to_slice (Std.Array.empty heap.Row)) =
      heap.put heap.Row.Insts.CoreMarkerCopy h.rows rows (Array.to_slice (Std.Array.empty heap.Row)))
    (sameFields : heap.put core.marker.CopyUsize vs fields (Array.to_slice (Std.Array.empty Usize)) =
      heap.put core.marker.CopyUsize h.ids fields (Array.to_slice (Std.Array.empty Usize))) :
    heap.Heap.insert_new {h with rows := rs, ids := vs, lookup_of := registry, lookups := indexes}
      (.Keyed rows fields) = ok (id,{out with lookup_of := registry, lookups := indexes}) := by
  simp only [heap.Heap.insert_new,heap.Heap.place,lift_ok,bind_ok,sameRows,sameFields] at insert ⊢
  obtain ⟨pair,put,insert⟩ := (bind_eq_ok ..).mp insert
  obtain ⟨⟨r,rr⟩,row,put⟩ := (bind_eq_ok ..).mp put
  obtain ⟨⟨v,vv⟩,field,put⟩ := (bind_eq_ok ..).mp put
  cases ok_injective put
  obtain ⟨hash,hashed,write⟩ := (bind_eq_ok ..).mp insert
  simp only [heap.Heap.publish] at write
  obtain ⟨cells,pushed,write⟩ := (bind_eq_ok ..).mp write
  obtain ⟨i,sub,write⟩ := (bind_eq_ok ..).mp write
  obtain ⟨k,slot,write⟩ := (bind_eq_ok ..).mp write
  obtain ⟨n,inc,write⟩ := (bind_eq_ok ..).mp write
  obtain ⟨⟨old,back⟩,atSlot,write⟩ := (bind_eq_ok ..).mp write
  cases ok_injective write
  simp only [row,field,uncurry,bind_ok,hashed,heap.Heap.publish,pushed,sub,slot,inc,atSlot]

end Lemma.Ir.Execution
