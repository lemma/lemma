module
public import Proofs.Machine.BytesRawGather

/-! The two decision scans allocate one suffix flag per copied condition
and one end flag. Each iteration overwrites the preceding flag in place. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.query.decide

namespace Lemma.Machine.GlobalBytes

abbrev FlagBody := RawCursor Bool → Result (ControlFlow (RawCursor Bool) (alloc.vec.Vec Bool))

def SuffixPath (n : Usize) (body : FlagBody) (out : alloc.vec.Vec Bool) :=
  ∃ k start, n + 1#usize = ok k ∧ k.val = n.val + 1 ∧
    alloc.vec.from_elem core.clone.CloneBool true k = ok start ∧
    History body (fun z _ => z.1.val.length = k.val ∧ GraphRoom z.1.val.length 1)
      (start,n) out ∧ out.val.length = k.val ∧ GraphRoom out.val.length 1

theorem suffixPath {n k : Usize} {start out} {body : FlagBody}
    (cap : n.val ≤ 2^30) (add : n + 1#usize = ok k)
    (init : alloc.vec.from_elem core.clone.CloneBool true k = ok start)
    (run : loop body (start,n) = ok out)
    (step : ∀ (v : alloc.vec.Vec Bool) (i : Usize) r, body (v,i) = ok r →
      i.val < v.val.length →
      match r with
      | .cont (w,j) => j.val < i.val ∧ w.val.length = v.val.length
      | .done w => w = v) : SuffixPath n body out := by
  have size : k.val = n.val+1 := by simpa using (usize_add_eq_ok.mp add).2
  have len : start.val.length = k.val := by
    obtain ⟨v,make,eq,-⟩ := spec_imp_exists (alloc.vec.from_elem_spec core.clone.CloneBool true k (by rfl))
    cases Result.ok_injective (init.symm.trans make)
    simp [eq]
  refine ⟨k,start,add,size,init,historyOfCall
    (fun z : RawCursor Bool => z.1.val.length = k.val ∧ z.2.val < k.val)
    (fun w => w.val.length = k.val ∧ GraphRoom w.val.length 1) run ⟨len,by dsimp only; omega⟩ ?_⟩
  rintro ⟨v,i⟩ ⟨eq,lt⟩ r call
  dsimp only at eq lt
  have room := requestRoom (show v.val.length ≤ 2^32 by omega) (show 1 ≤ 40 by decide)
  refine ⟨⟨eq,room⟩,?_⟩
  have edge := step v i r call (by omega)
  match r with
  | .cont (w,j) => exact ⟨edge.2.trans eq,edge.1.trans lt⟩
  | .done w => subst w; exact ⟨eq,room⟩

abbrev junctionFlags (h : eval.heap.Heap) (b : Bool) (rs : Slice eval.query.table.Rep)
    (z : RawCursor Bool) := junction_completes_loop.body h b rs z.1 z.2

abbrev findFlags (h : eval.heap.Heap) (rs : Slice eval.query.table.Rep) (fs : Slice Bool)
    (z : RawCursor Bool) := find_completes_loop.body h rs fs z.1 z.2

def JunctionFlags (h : eval.heap.Heap) (b : Bool) (rs : Slice eval.query.table.Rep) (m : Usize) :=
  ∃ v, junction_completes h b rs = ok v ∧ SuffixPath rs.len (junctionFlags h b rs) v ∧
    junction_reads_loop h b rs v 0#usize true = ok m

def FindFlags (h : eval.heap.Heap) (rs : Slice eval.query.table.Rep) (fs : Slice Bool) (m : Usize) :=
  ∃ v, find_completes h rs fs = ok v ∧ SuffixPath rs.len (findFlags h rs fs) v ∧
    find_reads_loop h rs v 0#usize true = ok m

theorem junctionSuffix {h b rs m} (cap : (rs : Slice eval.query.table.Rep).val.length ≤ 2^30)
    (call : junction_reads h b rs = ok m) : JunctionFlags h b rs m := by
  unfold junction_reads at call
  obtain ⟨v,make,read⟩ := (bind_eq_ok ..).mp call
  refine ⟨v,make,?_,read⟩
  unfold junction_completes at make
  obtain ⟨k,add,make⟩ := (bind_eq_ok ..).mp make
  obtain ⟨start,init,run⟩ := (bind_eq_ok ..).mp make
  refine suffixPath (by simpa using cap) add init run ?_
  intro c i r body lt
  dsimp only [junctionFlags,junction_completes_loop.body] at body
  split at body
  · obtain ⟨j,sub,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨rep,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨may,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨flag,-,body⟩ := (bind_eq_ok ..).mp body
    have dec : j.val = i.val - 1 := by simpa using (usize_sub_eq_ok.mp sub).2
    have pos : 0 < i.val := by scalar_tac
    have slot : c.val[j.val]? = some (c.val[j.val]'(by omega)) := List.getElem?_eq_getElem _
    rw [vec_index_mut_ok slot,bind_ok] at body
    cases Result.ok_injective body
    exact ⟨by omega,by simp [alloc.vec.Vec.set_val_eq]⟩
  · cases Result.ok_injective body
    rfl

theorem findSuffix {h rs fs m} (cap : (rs : Slice eval.query.table.Rep).val.length ≤ 2^30)
    (call : find_reads h rs fs = ok m) : FindFlags h rs fs m := by
  unfold find_reads at call
  obtain ⟨u,-,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨v,make,read⟩ := (bind_eq_ok ..).mp call
  refine ⟨v,make,?_,read⟩
  unfold find_completes at make
  obtain ⟨k,add,make⟩ := (bind_eq_ok ..).mp make
  obtain ⟨start,init,run⟩ := (bind_eq_ok ..).mp make
  refine suffixPath (by simpa using cap) add init run ?_
  intro c i r body lt
  dsimp only [findFlags,find_completes_loop.body] at body
  split at body
  · obtain ⟨j,sub,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨rep,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨may,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨flag,-,body⟩ := (bind_eq_ok ..).mp body
    have dec : j.val = i.val - 1 := by simpa using (usize_sub_eq_ok.mp sub).2
    have pos : 0 < i.val := by scalar_tac
    have slot : c.val[j.val]? = some (c.val[j.val]'(by omega)) := List.getElem?_eq_getElem _
    rw [vec_index_mut_ok slot,bind_ok] at body
    cases Result.ok_injective body
    exact ⟨by omega,by simp [alloc.vec.Vec.set_val_eq]⟩
  · cases Result.ok_injective body
    rfl

end Lemma.Machine.GlobalBytes
