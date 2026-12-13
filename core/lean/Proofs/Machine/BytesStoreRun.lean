module
public import Proofs.Machine.BytesHeapVisit
public import Proofs.Machine.BytesRawGather

/-! A sequence of generated calls transports the light index invariant forward
and the actual storage bound backward. Slot replacements are handled at intern. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.heap

namespace Lemma.Machine.GlobalBytes

structure StoreRun (h hv : Heap) (work : Prop) : Prop where
  length : h.cells.val.length ≤ hv.cells.val.length
  extend : Replay.LightInv h → hv.cells.val.length < Usize.max →
    Replay.LightInv hv ∧ HeapExtends h hv ∧
    ∀ {last}, HeapExtends hv last → HeapBytes last → work

namespace StoreRun

variable {h u hv : Heap} {P Q R : Prop}

theorem same (proof : P) : StoreRun h h P :=
  ⟨le_rfl,fun light _ => ⟨light,heapExtends_refl _,fun _ _ => proof⟩⟩

theorem intern {d i} (call : h.intern d = ok (i,hv))
    (shape : ShapeSpace d := by intro i t eq; cases eq) : StoreRun h hv (DraftCall h d i hv) := by
  refine ⟨Replay.intern_ok_len call,?_⟩
  intro light room
  have made := Replay.intern_ok_light light call room
  exact ⟨Replay.lightInv_of_internLight made,made.1,fun ext bytes =>
    draftCall call (storePrefix ext bytes) shape⟩

theorem map (run : StoreRun h hv P) (f : P → Q) : StoreRun h hv Q := by
  refine ⟨run.length,?_⟩
  intro light room
  obtain ⟨inv,ext,paid⟩ := run.extend light room
  exact ⟨inv,ext,fun pre bytes => f (paid pre bytes)⟩

theorem join (left : StoreRun h u P) (right : StoreRun u hv Q) (f : P → Q → R) :
    StoreRun h hv R := by
  refine ⟨left.length.trans right.length,?_⟩
  intro light room
  obtain ⟨mid,one,a⟩ := left.extend light (right.length.trans_lt room)
  obtain ⟨inv,two,b⟩ := right.extend mid room
  exact ⟨inv,heapExtends_trans one two,fun ext bytes =>
    f (a (heapExtends_trans two ext) bytes) (b ext bytes)⟩

theorem finish {nodes} (run : StoreRun h hv P) (wf : WfHeap nodes h)
    (room : hv.cells.val.length < Usize.max) (bytes : HeapBytes hv) : P :=
  (run.extend (Replay.lightInv_of_wf wf) room).2.2 (heapExtends_refl _) bytes

theorem paid {nodes} (run : StoreRun h hv P) (wf : WfHeap nodes h)
    (word : Usize.max = 2^64-1) (bytes : HeapBytes hv) : P := by
  have bound := bytes.1
  unfold VecFits cellBytes isizeMax at bound
  exact run.finish wf (by omega) bytes

/-- Include the writes of the stopping body, even if it suspends on a missing read. -/
theorem history {S T : Type} {body : S → Result (ControlFlow S T)}
    (before : S → Heap) (after : T → Heap) {work : S → ControlFlow S T → Prop} {s t}
    (inv : S → Prop) (post : T → Prop) (call : loop body s = ok t) (start : inv s)
    (step : ∀ z, inv z → ∀ r, body z = ok r → StoreRun (before z)
      (match r with | .cont y => before y | .done y => after y) (work z r) ∧
      match r with | .cont y => inv y | .done y => post y) :
    StoreRun (before s) (after t) (History body work s t) ∧ post t := by
  obtain ⟨path,last⟩ := historyOfCall inv post (work := fun z r => StoreRun (before z)
    (match r with | .cont y => before y | .done y => after y) (work z r)) call start step
  refine ⟨?_,last⟩
  clear last call start
  induction path with
  | stop eq edge => exact edge.map (.stop eq)
  | more eq edge _ ih => exact edge.join ih (.more eq)

theorem iterate {S T : Type} {body : S → Result (ControlFlow S T)}
    (before : S → Heap) (after : T → Heap) {work : S → ControlFlow S T → Prop} {s t}
    (call : loop body s = ok t)
    (step : ∀ z r, body z = ok r → StoreRun (before z)
      (match r with | .cont y => before y | .done y => after y) (work z r)) :
    StoreRun (before s) (after t) (History body work s t) :=
  (history before after (work := work) (fun _ => True) (fun _ => True) call trivial
    (fun z _ r eq => ⟨step z r eq,by cases r <;> trivial⟩)).1

end StoreRun

/-- A list borrows its thunk. A keyed row first interns an instance value,
then a ready thunk. Either lookup can hit independently. -/
def ElementWrites (h : Heap) (v k t : Usize) (hv : Heap) :=
  eval.cells.element h v k = ok (t,hv) ∧
  ((∃ span, h.cells.val[v.val]? = some (.List span) ∧ hv = h) ∨
    ∃ span rows row id mid, h.cells.val[v.val]? = some (.Keyed span rows) ∧
      (∃ data, h.rows_of span = ok data ∧ data.index_usize k = ok row) ∧
      DraftCall h (.Inst row.instance) id mid ∧ DraftCall mid (.Ready id) t hv)

theorem elementWrites {h v k t hv} (call : eval.cells.element h v k = ok (t,hv)) :
    StoreRun h hv (ElementWrites h v k t hv) := by
  have run := call
  unfold eval.cells.element at run
  obtain ⟨c,idx,run⟩ := (bind_eq_ok ..).mp run
  have pos := QueryCanon.vec_index_eq_ok idx
  cases c <;> try exact (fail_not_ok run).elim
  · iterate 3 obtain ⟨x,-,run⟩ := (bind_eq_ok ..).mp run
    cases Result.ok_injective run
    exact .same ⟨call,.inl ⟨_,pos,rfl⟩⟩
  obtain ⟨u,-,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨data,get,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨row,atRow,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨⟨id,mid⟩,make,run⟩ := (bind_eq_ok ..).mp run
  unfold eval.cells.value_inst at make
  change mid.intern (.Ready id) = ok (t,hv) at run
  exact (StoreRun.intern make).join (.intern run) fun one two =>
    ⟨call,.inr ⟨_,_,row,id,mid,pos,⟨data,get,atRow⟩,one,two⟩⟩

def FrameWrite (h : Heap) (frame op t j id : Usize) (hv : Heap) :=
  ∃ inst owner, eval.cells.frame_instance h frame = ok inst ∧ eval.cells.frame_owner h frame = ok owner ∧
    DraftCall h (.Frame inst owner { thunk := t, position := j, operator := op } frame) id hv

theorem frameWrite {h frame op t j id hv}
    (call : eval.cells.frame_extend h frame op t j = ok (id,hv)) :
    StoreRun h hv (FrameWrite h frame op t j id hv) := by
  unfold eval.cells.frame_extend at call
  obtain ⟨inst,get,call⟩ := (bind_eq_ok ..).mp call
  obtain ⟨owner,read,call⟩ := (bind_eq_ok ..).mp call
  exact (StoreRun.intern call).map fun put => ⟨inst,owner,get,read,put⟩

end Lemma.Machine.GlobalBytes
