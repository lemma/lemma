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

/-- A scalar draft changes no payload array. The cell bound still pays the
actual push and any rehash, including the first allocation. -/
theorem scalarDraft {h hv : Heap} {d id} (call : h.intern d = ok (id,hv))
    (cap : hv.cells.val.length ≤ 2^55)
    (direct : ∀ {before : Heap} {c placed},
      before.place d = ok (c,placed) → PlacePath before placed d) : DraftCall h d id hv :=
  ⟨call,Replay.intern_ok_shape call,internPathOf call (by unfold VecFits cellBytes isizeMax; omega)
    (.inr direct)⟩

theorem internUpper {a b : eval.heap.Heap} {d id} (call : a.intern d = ok (id,b)) :
    b.cells.val.length ≤ a.cells.val.length + 1 := by
  rcases Replay.intern_ok_shape call with ⟨-,rfl⟩ | ⟨-,eq,-⟩
  · exact Nat.le_succ _
  exact eq.le

theorem rootBound {h i owner f hv} (call : eval.cells.make_frame h i owner = ok (f,hv)) :
    hv.cells.val.length ≤ h.cells.val.length + 1 := by
  unfold eval.cells.make_frame at call
  exact internUpper call

theorem memberBound {h i label expr p hv}
    (call : eval.cells.member_place h i label expr = ok (p,hv)) :
    hv.cells.val.length ≤ h.cells.val.length + 1 := by
  unfold eval.cells.member_place at call
  obtain ⟨⟨f,x⟩,make,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  exact rootBound make

theorem rootWrite {h i owner f hv} (call : eval.cells.make_frame h i owner = ok (f,hv))
    (cap : hv.cells.val.length ≤ 2^55) : DraftCall h (.FrameRoot i owner) f hv := by
  apply scalarDraft call cap
  intro before c placed step
  cases Result.ok_injective step
  rfl

def MemberPlaceWrite (h : Heap) (i label expr : Usize) (p : eval.outcome.Place) (hv : Heap) :=
  p.expr = expr ∧ DraftCall h (.FrameRoot i (some label)) p.frame hv

theorem memberPlaceWrite {h i label expr p hv}
    (call : eval.cells.member_place h i label expr = ok (p,hv))
    (cap : hv.cells.val.length ≤ 2^55) : MemberPlaceWrite h i label expr p hv := by
  unfold eval.cells.member_place at call
  obtain ⟨⟨f,x⟩,make,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  exact ⟨rfl,rootWrite make cap⟩

theorem memberStore {h i l e p hv}
    (call : eval.cells.member_place h i l e = ok (p,hv)) : StoreRun h hv (MemberPlaceWrite h i l e p hv) := by
  unfold eval.cells.member_place at call
  obtain ⟨⟨f,x⟩,make,call⟩ := (bind_eq_ok ..).mp call
  cases Result.ok_injective call
  unfold eval.cells.make_frame at make
  exact (StoreRun.intern make).map fun paid => ⟨rfl,paid⟩

def MemberProbe (ctx : eval.context.Ctx) (h : Heap) (i l : Usize) :=
  ∃ d, eval.cells.instance_definition h i = ok d ∧
    (ctx.member d l = ok none ∨ ∃ m p hv, ctx.member d l = ok (some m) ∧
      eval.cells.member_place h i l m.expr = ok (p,hv) ∧ MemberPlaceWrite h i l m.expr p hv)

theorem elementStores {h v k t hv} (call : eval.cells.element h v k = ok (t,hv)) :
    StoreRun h hv (ElementWrites h v k t hv) ∧
    hv.cells.val.length ≤ h.cells.val.length + 2 ∧
    (hv.cells.val.length ≤ 2^55 → ElementWrites h v k t hv) := by
  have run := call
  unfold eval.cells.element at run
  obtain ⟨c,idx,run⟩ := (bind_eq_ok ..).mp run
  have pos := QueryCanon.vec_index_eq_ok idx
  cases c <;> try exact (fail_not_ok run).elim
  · iterate 3 obtain ⟨x,-,run⟩ := (bind_eq_ok ..).mp run
    cases Result.ok_injective run
    have borrowed : ElementWrites _ _ _ _ _ := ⟨call,.inl ⟨_,pos,rfl⟩⟩
    exact ⟨.same borrowed,by omega,fun _ => borrowed⟩
  obtain ⟨u,-,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨data,get,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨row,atRow,run⟩ := (bind_eq_ok ..).mp run
  obtain ⟨⟨id,mid⟩,make,run⟩ := (bind_eq_ok ..).mp run
  unfold eval.cells.value_inst at make
  change mid.intern (.Ready id) = ok (t,hv) at run
  have pair (one : DraftCall h (.Inst row.instance) id mid) (two : DraftCall mid (.Ready id) t hv) :
      ElementWrites h v k t hv := ⟨call,.inr ⟨_,_,row,id,mid,pos,⟨data,get,atRow⟩,one,two⟩⟩
  refine ⟨(StoreRun.intern make).join (.intern run) pair,?_,?_⟩
  · exact (internUpper run).trans (Nat.add_le_add_right (internUpper make) 1)
  intro cap
  refine pair (scalarDraft make ((Replay.intern_ok_len run).trans cap) ?_) (scalarDraft run cap ?_)
  all_goals
    intro before c placed step
    cases Result.ok_injective step
    rfl

theorem elementWrites {h v k t hv} (call : eval.cells.element h v k = ok (t,hv)) :
    StoreRun h hv (ElementWrites h v k t hv) := (elementStores call).1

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

def ElementAt (h : eval.heap.Heap) (p : eval.outcome.Place) (v e i j t : Usize)
    (q : eval.outcome.Place) (hv : eval.heap.Heap) :=
  ∃ h1, ElementWrites h v i t h1 ∧ i + 1#usize = ok j ∧
    eval.reads.element_place h1 p.expr p.frame t j e = ok (q,hv) ∧
    FrameWrite h1 p.frame p.expr t j q.frame hv ∧ q.expr = e

theorem elementAt {h h1 hv v e i j t q} {p : eval.outcome.Place}
    (elt : eval.cells.element h v i = ok (t,h1)) (inc : i + 1#usize = ok j)
    (make : eval.reads.element_place h1 p.expr p.frame t j e = ok (q,hv)) :
    StoreRun h hv (ElementAt h p v e i j t q hv) := by
  have run := make
  unfold eval.reads.element_place at run
  obtain ⟨⟨f,last⟩,frame,run⟩ := (bind_eq_ok ..).mp run
  cases Result.ok_injective run
  exact (elementWrites elt).join (frameWrite frame) fun a b => ⟨h1,a,inc,make,b,rfl⟩

end Lemma.Machine.GlobalBytes
