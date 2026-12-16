module
public import Proofs.Machine.BytesRawThunks
public import Proofs.Machine.BytesRawList

/-! Successful list builders count positions, including repeated expression and thunk ids. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link.HeapSpec Lemma.Link Lemma.Proofs
open Lemma.eval.steps_lists Lemma.eval.steps Lemma.eval.lists

namespace Lemma.Machine.GlobalBytes

abbrev literalBody (p : eval.outcome.Place) (es : Slice Usize) (z : ThunkCursor) :=
  step_list_loop.body p es z.1 z.2.1 z.2.2

def LiteralWrite (p : eval.outcome.Place) (es : Slice Usize) : BuilderWrite Usize :=
  fun h i t hv => ∃ e, es.index_usize i = ok e ∧ DraftCall h (.Pending e p.frame) t hv

def LiteralList (h : eval.heap.Heap) (p : eval.outcome.Place) (es : Slice Usize)
    (s : eval.outcome.Stepped) (hv : eval.heap.Heap) :=
  ∃ h1 ts v, ThunkPath (literalBody p es) es.val.length h (h1,ts) (LiteralWrite p es) ∧
    DraftCall h1 (.List ts.deref) v hv ∧ s = .Done (alloc.vec.Vec.new _) (.Val v)

theorem literalList {h p es s hv nodes} (spare : hv.cells.val.length < Usize.max)
    (wf : WfHeap nodes h) (size : es.val.length ≤ 2^28) (post : DoneStorage s hv)
    (call : step_list h p es = ok (s,hv)) : LiteralList h p es s hv := by
  unfold step_list at call
  obtain ⟨⟨h1,ts⟩,run,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨⟨v,h2⟩,put,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  suffices built : StoreRun h h1 (ThunkPath (literalBody p es) es.val.length h (h1,ts) (LiteralWrite p es)) by
    obtain ⟨path,done⟩ := (built.join (.intern put) And.intro).finish wf spare (post _ _ rfl)
    exact ⟨h1,ts,v,path,done,rfl⟩
  refine (thunkPath (body := literalBody p es) (n := es.val.length) (LiteralWrite p es) (by omega) run ?_).2
  intro heap u i r body
  dsimp only [literalBody,step_list_loop.body] at body
  split at body
  · obtain ⟨a,get,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨⟨x,h3⟩,pend,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
    obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
    cases Result.ok_injective body
    unfold eval.cells.thunk_pending at pend
    exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push,
      (StoreRun.intern pend).map fun paid => ⟨a,get,paid⟩⟩
  cases Result.ok_injective body
  exact ⟨by scalar_tac,rfl⟩

abbrev mappedBody (p : eval.outcome.Place) (e v n : Usize) (z : ThunkCursor) :=
  step_map_loop.body p.frame p.expr e v n z.1 z.2.1 z.2.2

def SingleRead (a : eval.outcome.Place) (rs : alloc.vec.Vec eval.outcome.Place) :=
  one_read a = ok rs ∧ rs.val = [a] ∧ GraphRoom rs.val.length placeBytes

theorem singleRead {a rs} (put : one_read a = ok rs) : SingleRead a rs := by
  have one := spec_at (Lists.one_read_spec a) put
  exact ⟨put,one,rawRoom (by simp [one]) (by decide)⟩

def MapWrites (p : eval.outcome.Place) (e v : Usize) : BuilderWrite Usize :=
  fun h i x hv => ∃ t h1 j f h2, ElementWrites h v i t h1 ∧ i + 1#usize = ok j ∧
    FrameWrite h1 p.frame p.expr t j f h2 ∧ DraftCall h2 (.Pending e f) x hv

def MapRaw (h : eval.heap.Heap) (m : eval.outcome.Memo) (p : eval.outcome.Place)
    (l e : Usize) (s : eval.outcome.Stepped) (hv : eval.heap.Heap) :=
  (∀ q k, s = .Need q k → list_operand h m p.frame l = ok (.Need q,hv) ∧ k = 0#usize) ∧
  ∀ rs o, s = .Done rs o → ∃ a, SingleRead a rs ∧
    (list_operand h m p.frame l = ok (.Pass a o,hv) ∨ ∃ v n heap h1 ts id,
      list_operand h m p.frame l = ok (.Elements a v n,heap) ∧ n.val ≤ 2^30 ∧
      ThunkPath (mappedBody p e v n) n.val heap (h1,ts) (MapWrites p e v) ∧ DraftCall h1 (.List ts.deref) id hv ∧ o = .Val id)

theorem mapRaw {h m p l e s hv nodes} (spare : hv.cells.val.length < Usize.max)
    (wf : WfHeap nodes h) (small : CellsSmall h) (post : DoneStorage s hv)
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
    obtain ⟨cap,same⟩ := operandSize small read
    subst heap
    unfold eval.cells.value_list at put
    suffices built : StoreRun h h2 (ThunkPath (mappedBody p e v n) n.val h (h2,ts) (MapWrites p e v)) by
      obtain ⟨path,done⟩ := (built.join (.intern put) And.intro).finish wf spare (post _ _ rfl)
      exact ⟨a,singleRead one,.inr ⟨v,n,h,h2,ts,id,read,cap,path,done,rfl⟩⟩
    refine (thunkPath (body := mappedBody p e v n) (MapWrites p e v) cap run ?_).2
    intro x u i r body
    dsimp only [mappedBody,step_map_loop.body] at body
    split at body
    · obtain ⟨⟨t,h4⟩,elt,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨j,inc,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨f,h5⟩,frame,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨⟨y,h6⟩,pend,body⟩ := (bind_eq_ok ..).mp body
      obtain ⟨w,push,body⟩ := (bind_eq_ok ..).mp body
      cases Result.ok_injective body
      unfold eval.cells.thunk_pending at pend
      exact ⟨by scalar_tac,by simpa using (usize_add_eq_ok.mp inc).2,_,push,
        (elementWrites elt).join ((frameWrite frame).join (.intern pend) And.intro)
          fun element writes => ⟨t,h4,j,f,h5,element,inc,writes⟩⟩
    cases Result.ok_injective body
    exact ⟨by scalar_tac,rfl⟩

end Lemma.Machine.GlobalBytes
