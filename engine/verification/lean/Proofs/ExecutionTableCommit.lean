module
public import Proofs.ExecutionTableStorage
public import Proofs.ExecutionLookupIndex

/-! The table id and registry position are fixed before publication.
The two columns and the lookup become available under that one id. -/
@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec Lemma.Link.Merge

namespace Lemma.Ir.Execution

open Lemma.eval PlanRoom

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {h out : heap.Heap} {id : Usize} {nodes : List ir.program.Node}
    {rows : Slice heap.Row} {values : Slice Usize} {index : keyed.KeyedIndex}

/-- On a miss the new id is the former cell count and the mapping
points at the previous end of the registry. -/
theorem table_components (wf : WfHeap nodes h) (room : h.cells.val.length + 2 ≤ Usize.max)
    (valid : DraftValid h (.Keyed rows values))
    (parts : ∀ j ∈ draftParts (.Keyed rows values), j < h.cells.val.length)
    (miss : h.find (.Keyed rows values) = ok none)
    (built : keyed.keyed_index h rows values = ok index)
    (original : keyed.intern_table h rows values = ok (id,out)) :
    ∃ cell indexes mapping, h.intern (.Keyed rows values) = ok (id,cell) ∧
      h.lookups.push index = ok indexes ∧
      h.lookup_of.insert (h.cells.len,0#usize,0#usize) h.lookups.len = ok (true,mapping) ∧
      out = {cell with lookups := indexes,lookup_of := mapping} := by
  obtain ⟨⟨table,cell⟩,intern,ext,inv,len,⟨c,atId,view⟩,same,fresh,registry,old⟩ :=
    spec_imp_exists (intern_inv_spec h (.Keyed rows values) wf.inv
      (fun no => False.elim no) room valid parts trivial trivial)
  simp only at ext atId view fresh registry old
  have newId : table = h.cells.len := by
    rcases fresh with eq | ⟨_,_,size⟩
    · subst cell
      obtain ⟨found,run,foundOk⟩ := spec_imp_exists (find_spec h (.Keyed rows values) wf.inv.index)
      rw [miss,ok.injEq] at run
      subst found
      exact False.elim (foundOk _ c atId view)
    · exact UScalar.eq_of_val_eq (by simpa using size)
  subst table
  have sameIndex := keyed_index_extend ext built
  simp only [keyed.intern_table,intern,uncurry,bind_ok,ite_true,sameIndex,registry,old] at original
  obtain ⟨indexes,push,original⟩ := (bind_eq_ok ..).mp original
  obtain ⟨slot,minus,original⟩ := (bind_eq_ok ..).mp original
  have small : h.lookups.val.length < Usize.max := by have := wf.lookups.2.1.1; omega
  obtain ⟨v,pushed,contents⟩ := spec_imp_exists (alloc.vec.Vec.push_spec h.lookups index small)
  cases ok_injective (pushed.symm.trans push)
  have eq : slot = h.lookups.len := by
    have := (usize_sub_eq_ok.mp minus).2
    apply UScalar.eq_of_val_eq
    simp [contents] at this ⊢
    omega
  subst slot
  obtain ⟨⟨added,mapping⟩,write,original⟩ := (bind_eq_ok ..).mp original
  cases added with
  | false => simp [uncurry,massert] at original
  | true =>
    simp [uncurry,massert] at original
    obtain ⟨rfl,rfl⟩ := original
    exact ⟨cell,_,mapping,intern,push,write,rfl⟩

theorem table_ready {s u t v : M} {a b x y : Nat} {grow : Bool} {ready : heap.Heap}
    {rb fb indexes} (state : M) (mapping : table.KeyTable)
    (few : ChunksFew h) (room : h.cells.val.length + 2 ≤ Usize.max)
    (reserved : (if grow then h.grow else ok h) = ok ready)
    (insert : ready.insert_new (.Keyed rows values) = ok (id,out))
    (push : h.lookups.push index = ok indexes)
    (rowData : ChunkReady host s h.rows rows.len a b t rb)
    (fieldData : ChunkReady host u h.ids values.len x y v fb) :
    (do
      let self2 ←
        if grow
        then eval.heap.Heap.grow { h with lookup_of := mapping }
        else ok { h with lookup_of := mapping }
      let self3 ←
        match rb with
        | none => ok self2
        | some row =>
          do
          let v3 ← alloc.vec.Vec.push self2.rows row
          ok { self2 with rows := v3 }
      let self4 ←
        match fb with
        | none => ok self3
        | some row =>
          do
          let v3 ← alloc.vec.Vec.push self3.ids row
          ok { self3 with ids := v3 }
      let v3 ← alloc.vec.Vec.push self4.lookups index
      let (i2, self5) ←
        eval.heap.Heap.insert_new { self4 with lookups := v3 }
          (eval.heap.Draft.Keyed rows values)
      ok (core.result.Result.Ok i2, self5, state) : Result (core.result.Result Usize storage.Stop × heap.Heap × M)) =
      ok (.Ok id,{out with lookup_of := mapping, lookups := indexes},state) := by
  have grew : (if grow then heap.Heap.grow {h with lookup_of := mapping}
      else ok {h with lookup_of := mapping}) = ok {ready with lookup_of := mapping} := by
    cases grow
    · simp at reserved
      subst ready
      rfl
    · exact grow_lookup_of reserved mapping
  obtain ⟨idx,rfl⟩ : ∃ idx, ready = {h with index := idx} := by
    cases grow
    · exact ⟨h.index,(ok_injective reserved).symm⟩
    · exact grow_index_only reserved
  have space := ChunksFew.room few (by omega)
  obtain ⟨rs,row,sameRows⟩ := rowData.column rows heap.Row.Insts.CoreMarkerCopy space.2.2.2.1
  obtain ⟨vs,field,sameFields⟩ := fieldData.column values core.marker.CopyUsize space.1
  have finish := insert_table_registry insert mapping indexes sameRows sameFields
  rw [grew,bind_ok]
  cases rb <;> cases fb <;>
    simp only [attachColumn,ok.injEq] at row field <;>
    simp only [bind_ok, row, field, push, finish, uncurry]

end Lemma.Ir.Execution
