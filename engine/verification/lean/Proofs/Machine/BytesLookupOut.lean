module
public import Proofs.Machine.BytesLookupProbe
public import Proofs.Steps.KeyedLookup

/-! Only Values enters lookup_out. A successful concrete step excludes
an empty operand slice, a non-table head and a non-scalar tail. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.keyed

namespace Lemma.Machine.GlobalBytes

def LookupResult (ctx : eval.context.Ctx) (h : eval.heap.Heap) (frame : Usize)
    (rows : Slice eval.heap.Row) (keys : Slice Usize) (found : Option Usize)
    (o : eval.outcome.Outcome) (hv : eval.heap.Heap) :=
  match found with
  | none => ∃ copy, eval.copies.copy_ids keys = ok copy ∧ copy.val = keys.val ∧
      CountedPushPath (copyBody keys) keys.val.length idBytes (alloc.vec.Vec.new _) copy ∧
      RaisePath ctx h frame (.Match copy) o hv
  | some i => ∃ row id, rows.val[i.val]? = some row ∧
      eval.cells.value_inst h row.instance = ok (id,hv) ∧ DraftCall h (.Inst row.instance) id hv ∧
      o = eval.outcome.Outcome.Val id

def LookupPath (ctx : eval.context.Ctx) (h : eval.heap.Heap) (frame : Usize)
    (vs : Slice Usize) (o : eval.outcome.Outcome) (hv : eval.heap.Heap) :=
  lookup_out ctx h frame vs = ok (some o,hv) ∧
  ∃ table r v keys scalars slot idx rows ids found, vs.val[0]? = some table ∧
    h.cells.val[table.val]? = some (.Keyed r v) ∧ keys.val = vs.val.drop 1 ∧
    ScalarPath h keys scalars ∧ h.lookup_of.get (table,0#usize,0#usize) = ok (some slot) ∧
    h.lookups.val[slot.val]? = some idx ∧ KeyedIndexFits idx ∧
    h.rows_of r = ok rows ∧ h.ids_of v = ok ids ∧ MatchReads h ∧
    RowProbe h idx rows ids keys scalars.deref found ∧ LookupResult ctx h frame rows keys found o hv

set_option maxHeartbeats 600000 in
theorem lookupPath {nodes ctx h frame vs o hv} (wf : WfHeap nodes h) (small : CellsSmall h)
    (limit : h.cells.val.length ≤ visitCells) (cap : (vs : Slice Usize).val.length ≤ 2^30)
    (post : WfHeap nodes hv) (bytes : HeapBytes hv)
    (call : lookup_out ctx h frame vs = ok (some o,hv)) : LookupPath ctx h frame vs o hv := by
  refine ⟨call,?_⟩
  unfold lookup_out at call
  obtain ⟨empty,-,call⟩ := (bind_eq_ok ..).mp call
  split at call
  · cases Result.ok_injective call
  obtain ⟨table,first,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨cell,get,call⟩ := (bind_eq_ok ..).mp call
  cases cell <;> try cases Result.ok_injective call
  rename_i r v
  obtain ⟨keys,slice,call⟩ := (bind_eq_ok ..).mp call
  have head : vs.val[0]? = some table := by simpa using QueryCanon.slice_index_eq_ok first
  have len := (List.getElem?_eq_some_iff.mp head).1
  have tail := spec_at (kd_slice_tail_spec vs len) slice
  have count : keys.val.length ≤ 2^30 := by rw [tail,List.length_drop]; omega
  obtain ⟨result,build,call⟩ := (bind_eq_ok ..).mp call
  cases result with
  | none => cases Result.ok_injective call
  | some scalars =>
    have path := scalarPath wf small count build
    obtain ⟨atSlot,fetch,call⟩ := (bind_eq_ok ..).mp call
    cases atSlot with
    | none => simp at call
    | some slot =>
      obtain ⟨idx,loc,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨rows,rs,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨ids,values,call⟩ := (bind_eq_ok ..).mp call
      obtain ⟨found,probe,call⟩ := (bind_eq_ok ..).mp call
      have pos := QueryCanon.vec_index_eq_ok loc
      obtain ⟨-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,-,each⟩ := visitBytes wf small (by omega)
      have reads := matchReads wf small
      refine ⟨table,r,v,keys,scalars,slot,idx,rows,ids,found,head,QueryCanon.vec_index_eq_ok get,
        tail,path,fetch,pos,each idx (List.mem_of_getElem? pos),rs,values,reads,
        rowProbe wf reads (by simpa using path.2.2.2.2) probe,?_⟩
      cases found with
      | none =>
        obtain ⟨copy,make,call⟩ := (bind_eq_ok ..).mp call
        obtain ⟨⟨out,hv'⟩,raise,call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
        exact ⟨copy,make,by have eq := spec_at (Lists.copy_ids_spec keys) make; exact eq,
          copyPath (count.trans (by decide)) (by decide) make,
          raisePath wf (limit.trans (by decide)) bytes (Replay.wf_room post)
            (by intro t eq; cases eq) raise⟩
      | some i =>
        obtain ⟨row,atRow,call⟩ := (bind_eq_ok ..).mp call
        obtain ⟨⟨id,hv'⟩,make,call⟩ := (bind_eq_ok ..).mp call
        cases Result.ok_injective call
        exact ⟨row,id,QueryCanon.slice_index_eq_ok atRow,make,
          draftCall make (storePrefix (heapExtends_refl _) bytes),rfl⟩

end Lemma.Machine.GlobalBytes
