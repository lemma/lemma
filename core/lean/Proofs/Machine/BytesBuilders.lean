module
public import Proofs.Machine.BytesRawThunks
public import Proofs.Machine.BytesRawList

/-! Successful list builders count positions, including repeated expression and thunk ids. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.steps_lists Lemma.eval.steps Lemma.eval.lists

namespace Lemma.Machine.GlobalBytes

def DoneStorage (s : eval.outcome.Stepped) (hv : eval.heap.Heap) :=
  ∀ rs o, s = .Done rs o → HeapBytes hv

theorem listSize {h v n} (small : CellsSmall h) (call : eval.cells.list_len h v = ok (some n)) :
    n.val ≤ 2^30 := by
  unfold eval.cells.list_len at call
  obtain ⟨c,idx,call⟩ := (bind_eq_ok ..).mp call
  have cap := small c (List.mem_of_getElem? (QueryCanon.vec_index_eq_ok idx))
  cases c <;> cases Result.ok_injective call
  · exact cap
  · exact cap.1

theorem operandSize {h m f l a v n heap} (small : CellsSmall h)
    (read : list_operand h m f l = ok (.Elements a v n,heap)) : n.val ≤ 2^30 := by
  unfold list_operand at read
  obtain ⟨o,-,read⟩ := (bind_eq_ok ..).mp read
  cases o with
  | none => cases Result.ok_injective read
  | some o =>
    cases o with
    | Violation => cases Result.ok_injective read
    | Val =>
      obtain ⟨len,get,read⟩ := (bind_eq_ok ..).mp read
      cases len with
      | none => simp at read
      | some => cases Result.ok_injective read; exact listSize small get

abbrev literalBody (p : eval.outcome.Place) (es : Slice Usize) (z : ThunkCursor) :=
  step_list_loop.body p es z.1 z.2.1 z.2.2

def LiteralList (h : eval.heap.Heap) (p : eval.outcome.Place) (es : Slice Usize)
    (s : eval.outcome.Stepped) (hv : eval.heap.Heap) :=
  ∃ h1 ts v, ThunkPath (literalBody p es) es.val.length h (h1,ts) ∧
    DraftCall h1 (.List ts.deref) v hv ∧ s = .Done (alloc.vec.Vec.new _) (.Val v)

theorem literalList {h p es s hv} (size : es.val.length ≤ 2^28) (post : DoneStorage s hv)
    (call : step_list h p es = ok (s,hv)) : LiteralList h p es s hv := by
  unfold step_list at call
  obtain ⟨⟨h1,ts⟩,run,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨v,h2⟩,put,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  refine ⟨h1,ts,v,thunkPath (by omega) run ?_,
    draftCall put (storePrefix (heapExtends_refl _) (post _ _ rfl)),rfl⟩
  intro heap u i r body
  dsimp only [literalBody,step_list_loop.body] at body
  split at body
  · obtain ⟨a,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨x,h3⟩,-,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
  cases Result.ok_injective body
  exact ⟨by scalar_tac,rfl⟩

abbrev mappedBody (p : eval.outcome.Place) (e v n : Usize) (z : ThunkCursor) :=
  step_map_loop.body p.frame p.expr e v n z.1 z.2.1 z.2.2

def SingleRead (a : eval.outcome.Place) (rs : alloc.vec.Vec eval.outcome.Place) :=
  one_read a = ok rs ∧ rs.val = [a] ∧ GraphRoom rs.val.length placeBytes

theorem singleRead {a rs} (put : one_read a = ok rs) : SingleRead a rs := by
  have one := spec_at (Lists.one_read_spec a) put
  exact ⟨put,one,rawRoom (by simp [one]) (by decide)⟩

def MapRaw (h : eval.heap.Heap) (m : eval.outcome.Memo) (p : eval.outcome.Place)
    (l e : Usize) (s : eval.outcome.Stepped) (hv : eval.heap.Heap) :=
  (∀ q k, s = .Need q k → list_operand h m p.frame l = ok (.Need q,hv) ∧ k = 0#usize) ∧
  ∀ rs o, s = .Done rs o → ∃ a, SingleRead a rs ∧
    (list_operand h m p.frame l = ok (.Pass a o,hv) ∨ ∃ v n heap h1 ts id,
      list_operand h m p.frame l = ok (.Elements a v n,heap) ∧ n.val ≤ 2^30 ∧
      ThunkPath (mappedBody p e v n) n.val heap (h1,ts) ∧ DraftCall h1 (.List ts.deref) id hv ∧ o = .Val id)

theorem mapRaw {h m p l e s hv} (small : CellsSmall h) (post : DoneStorage s hv)
    (call : step_map h m p l e = ok (s,hv)) : MapRaw h m p l e s hv := by
  refine ⟨fun _ _ eq => mapNeed (eq ▸ call),?_⟩
  rintro rs o rfl
  unfold step_map at call
  obtain ⟨⟨lr,heap⟩,read,call⟩ := (bind_eq_ok ..).mp call
  simp only [Std.uncurry_apply_pair] at call
  cases lr with
  | Need => cases Result.ok_injective call
  | Pass a o =>
    obtain ⟨v,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    exact ⟨a,singleRead put,.inl read⟩
  | Elements a v n =>
    obtain ⟨⟨h2,ts⟩,run,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨r,one,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨⟨id,h3⟩,put,call⟩ := (bind_eq_ok ..).mp call
    cases Result.ok_injective call
    have cap := operandSize small read
    refine ⟨a,singleRead one,.inr ⟨v,n,heap,h2,ts,id,read,cap,thunkPath cap run ?_,
      draftCall put (storePrefix (heapExtends_refl _) (post _ _ rfl)),rfl⟩⟩
    intro x u i r body
    dsimp only [mappedBody,step_map_loop.body] at body
    split at body
    · obtain ⟨⟨t,h4⟩,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      iterate 2 obtain ⟨⟨y,h5⟩,-,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push⟩
    cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩

end Lemma.Machine.GlobalBytes
