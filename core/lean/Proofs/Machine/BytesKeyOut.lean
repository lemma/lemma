module
public import Proofs.Machine.BytesOrderInputs
public import Proofs.Machine.BytesKeyConflict
public import Proofs.Machine.BytesKeyTable
public import Proofs.Query.RustLists2One

/-! Discharge the local producer bounds at the flat row selected by the
query odometer. An index can fail solely on conflicts. Unique raises
only on empty parts, even if some other rows also conflict. -/

@[expose] public section

open Aeneas Aeneas.Std Result Lemma.Link Lemma.Link.HeapSpec Lemma.Link.QueryWorld
open Lemma.Proofs Lemma.eval.keyed Lemma.eval.heap Lemma.eval.outcomes Lemma.Link.QueryLists

namespace Lemma.Machine.GlobalBytes

def KeyRaise (ctx : eval.context.Ctx) (h : Heap) (f : Usize) (index : Bool)
    (rows : alloc.vec.Vec Row) (vs : Slice Usize) (e c : alloc.vec.Vec Usize)
    (o : eval.outcome.Outcome) (hv : Heap) :=
  ∃ v w, EmptyReqPath e v ∧ (if index then ConflictReqPath rows vs c v w else w = v) ∧
    RaiseAllPath ctx h f w.deref o hv

theorem keyRaise {ctx h f} {index : Bool} {rows vs} {e c : alloc.vec.Vec Usize} {o hv nodes rl} (word : Usize.max = 2^64-1)
    (rep : RowsRep nodes h ((vs : Slice Usize).val.map (·.val)) (rows : alloc.vec.Vec Row).val rl)
    (size : vs.val.length ≤ 2^51) (limit : e.val.length + c.val.length ≤ 2^52)
    (initial : WfHeap nodes h) (cap : h.cells.val.length ≤ 2^55)
    (wf : WfHeap nodes hv) (bytes : HeapBytes hv)
    (call : (do
      let v ← keyed_rows_loop0 e (alloc.vec.Vec.new _) 0#usize
      if index then
        let w ← keyed_rows_loop1 rows vs c v 0#usize
        raise_all ctx h f w.deref
      else raise_all ctx h f v.deref) = ok (some o,hv)) : KeyRaise ctx h f index rows vs e c o hv := by
  obtain ⟨v,build,call⟩ := (bind_eq_ok ..).mp call
  have empty := emptyReqPath (by omega) build
  have n : v.val.length = e.val.length := by simp [empty.2]
  have keys : ∀ req ∈ v.val, KeyRequirement req := by
    rw [empty.2]
    intro req mem
    obtain ⟨x,-,rfl⟩ := List.mem_map.mp mem
    trivial
  cases index with
  | false =>
    exact ⟨v,v,empty,rfl,raiseAllPath word initial cap wf bytes (by simp; omega)
      (by simpa using keys) call⟩
  | true =>
    obtain ⟨w,add,call⟩ := (bind_eq_ok ..).mp call
    have path := conflictReqPath rep size (by omega) keys add
    exact ⟨v,w,empty,path,raiseAllPath word initial cap wf bytes (by simp [path.2.1,n]; exact limit)
      (by simpa using path.2.2) call⟩

def KeyedPath (ctx : eval.context.Ctx) (h : Heap) (f : Usize) (index : Bool)
    (vs : Slice Usize) (o : eval.outcome.Outcome) (hv : Heap) :=
  OrderReads h ∧ ∃ rows e c distinct clear, parse_rows ctx h vs = ok (some rows) ∧
    PushRoom rows.val.length rowBytes ∧ keyed_rows ctx h f index rows vs = ok (some o,hv) ∧
    empty_parts h rows.deref vs = ok e ∧ PushRoom e.val.length idBytes ∧
    ConflictPath h rows.deref vs c ∧ c.is_empty = ok distinct ∧ e.is_empty = ok clear ∧
    if !clear || (index && !distinct) then KeyRaise ctx h f index rows vs e c o hv
    else ∃ id, o = .Val id ∧ if index then TablePath h rows.deref vs id hv
      else DraftCall h (.Bool distinct) id hv

theorem keyedPath {ctx h f index vs o hv} (word : Usize.max = 2^64-1)
    (small : CellsSmall h) (input : KeyInput ctx h vs) (size : vs.val.length ≤ 2^51)
    (initial : WfHeap ctx.program.exprs.nodes.val h) (cap : h.cells.val.length ≤ 2^55)
    (wf : WfHeap ctx.program.exprs.nodes.val hv) (bytes : HeapBytes hv)
    (count : hv.cells.val.length ≤ 2^55)
    (call : keyed_out ctx h f index vs = ok (some o,hv)) : KeyedPath ctx h f index vs o hv := by
  obtain ⟨P,xs,program,values,planned⟩ := input
  unfold keyed_out at call
  obtain ⟨opt,parse,call⟩ := (bind_eq_ok ..).mp call
  cases opt with
  | none => cases Result.ok_injective call
  | some rows =>
  have parsed := spec_at (kd_parse_rows_spec ctx h P program vs xs values) parse
  cases pr : P.parseRows xs.length xs with
  | none => rw [pr] at parsed; exact False.elim parsed
  | some rl =>
  rw [pr] at parsed
  obtain ⟨rep,-⟩ := parsed
  obtain ⟨bound,last⟩ := planned rl pr
  have len := (kd_rowsRep_length rep).le.trans bound
  have xsSize : xs.length ≤ 2^51 := by
    rw [← values.length_eq]
    simpa
  obtain ⟨-,rowSize,parts,budget⟩ := keyed_out_bounds P xsSize values pr rep
  have deref : RowsRep ctx.program.exprs.nodes.val h (vs.val.map (·.val)) rows.deref.val rl := by
    rw [s1_deref_val]
    exact rep
  have rowsCall : keyed_rows ctx h f index rows vs = ok (some o,hv) := call
  unfold keyed_rows at rowsCall
  obtain ⟨e,empties,rowsCall⟩ := (bind_eq_ok ..).mp rowsCall
  obtain ⟨c,conflicts,rowsCall⟩ := (bind_eq_ok ..).mp rowsCall
  obtain ⟨distinct,test,rowsCall⟩ := (bind_eq_ok ..).mp rowsCall
  obtain ⟨clear,check,rowsCall⟩ := (bind_eq_ok ..).mp rowsCall
  have eRep := spec_at (kd_empty_parts_spec h rows.deref vs rl deref (by omega)) empties
  have eLen : e.val.length = (Ir.emptyParts rl).length := by simpa [ids] using eRep.length_eq
  have cPath := conflictPath word deref size (by simpa using len) last conflicts
  have cLen : c.val.length ≤ rows.val.length := by simpa using cPath.2.1
  refine ⟨orderReads initial small,rows,e,c,distinct,clear,parse,pushRoom (keyed_vec_fits (by omega) (by decide)) (by decide),
    call,empties,pushRoom (keyed_vec_fits (by omega) (by decide)) (by decide),cPath,test,check,?_⟩
  rw [show keyed_rows_loop2 = keyed_rows_loop0 from rfl,show keyed_rows_loop3 = keyed_rows_loop1 from rfl]
    at rowsCall
  cases clear <;> cases index <;> cases distinct <;> simp only [Bool.false_eq_true,↓reduceIte,
    Bool.not_true,Bool.not_false,Bool.and_true,Bool.and_false,Bool.or_true,Bool.or_false] at rowsCall ⊢
  all_goals first
    | exact keyRaise word rep size (by omega) initial cap wf bytes rowsCall
    | (obtain ⟨⟨id,m⟩,make,rowsCall⟩ := (bind_eq_ok ..).mp rowsCall
       cases Result.ok_injective rowsCall
       refine ⟨id,rfl,?_⟩
       first
       | exact tablePath word deref size (by simpa using len) last initial wf bytes count make
       | exact draftCall make (storePrefix (heapExtends_refl _) bytes))

end Lemma.Machine.GlobalBytes
