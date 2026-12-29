module
public import Proofs.Query.DirectWorld
public import Proofs.Query.WorldRep
public import Proofs.Heap.Slots

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link.HeapSpec

namespace Lemma.Link

open eval.query.table eval.query.world

variable {W : World} {r full : Record} {w : Ir.Late.World}

theorem Resolves.material (res : Resolves w W r full) :
    WorldStorage.material W r = ok full := by
  rcases res with ⟨own,rfl⟩ | ⟨shared,_,i,p,read,_,get,_,_,rfl⟩
  · simp [WorldStorage.material,own]
  · have first : r.reads.items.val[(0#usize).val]? = some i := by simp [read]
    simp only [WorldStorage.material,shared,↓reduceIte,vec_index_ok first,
      PlaceTable.record,vec_index_ok get,bind_ok]

theorem Resolves.fields (res : Resolves w W r full) :
    full.rep = r.rep ∧ full.reads = r.reads ∧ full.ways = r.ways ∧ full.global = r.global := by
  rcases res with ⟨_,rfl⟩ | ⟨_,_,_,_,_,_,_,_,_,rfl⟩ <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem Resolves.checked {M : Type} (host : eval.storage.Storage M) (state : M)
    {id : Usize} (get : W.table.record id = ok r) (res : Resolves w W r full) :
    World.copy_record (RecordBuffer.Blanket host) W id state =
      Record.try_copy (eval.table.IndexBuffer.Blanket host) full state := by
  rcases res with ⟨own,rfl⟩ | ⟨shared,_,i,p,read,_,saved,_,_,rfl⟩
  · simp [World.copy_record,get,own,RecordBuffer.Blanket.duplicate]
  · have first : r.reads.items.val[(0#usize).val]? = some i := by simp [read]
    have producer : W.table.record i = ok p := vec_index_ok saved
    simp only [World.copy_record,get,shared,↓reduceIte,vec_index_ok first,producer,bind_ok,
      RecordBuffer.Blanket.materialize,Record.try_copy]
    rfl

end Lemma.Link
