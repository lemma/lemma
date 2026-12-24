module
public import Proofs.Query.HostSpacePrefix
public import Proofs.Machine.EvaluationSpace

@[expose] public section

open Aeneas Aeneas.Std Result WP Lemma.Proofs Lemma.Link Lemma.Link.HeapSpec

namespace Lemma.Ir.Execution

open PlanRoom Lemma.eval

variable {M : Type} {host : storage.Storage M} {m : Machine} {live : M → List Event → Prop}
    {s : InferenceLayout} {a : StrictAbi s} {t : TableAbi} {pending dense : Usize}

theorem HeapVectors.frames {cell word : Usize} (v : HeapVectors host m live cell word) :
    Lemma.Machine.FrameHost host m live cell word := by
  refine ⟨v.cellSize,v.wordSize,?_⟩
  intro state xs h inst nodes j label here paid valid rep
  obtain ⟨g,cap,cell⟩ := v.reservations here h (.FrameRoot inst (some label)) []
  refine ⟨g,cap,?_⟩
  intro miss
  exact ⟨by simpa using cell.cells miss state (by simpa using here),by simpa using cell.slots miss⟩

/-- The non-tracing evaluator and the tracing visitor use identical stack,
    operator and memo storage. -/
theorem StrictVectors.evalSupply {tracing : Bool} (v : StrictVectors host m live a) (tables : TableVectors v.strict t)
    (passes : ∀ {state xs}, live state xs → Passed m xs) (layout : ForwardLayout v.strict)
    (indices : IndexLive m live)
    (stack : QueryVector stacks.Pending host m live pending)
    (entries : QueryVector outcome.Entry host m live dense) (size : dense.val ≤ 32)
    (initial : M) :
    EvalSupply host m initial tracing live
      (fun state stack xs => StackHistory host m initial tracing state stack xs ∧ live state xs) := by
  have machine := tables.machine v.width passes layout
  let memo : ∀ {state xs}, live state xs → MemoBuffers host m state xs :=
    fun here => ⟨live,here,a.place,a.placeSize,v.places.fresh,dense,s.word,size,
      a.native.wordSize,entries.fresh,v.heapStorage.words.fresh⟩
  refine ⟨Iff.rfl,?_,fun h => machine.steps _ _ h.2,?_,?_⟩
  · intro state st xs h
    exact stack.push v.width indices h.2 h.1.passed st
  · intro state st xs h
    exact ⟨memo h.2,fun x => x⟩
  · intro state st xs h e
    obtain ⟨cap,observed⟩ := entries.batch h.2 e.entries e.entries.val.length
    exact ⟨memo h.2,cap,observed,fun x => x⟩

/-- All operator, memo and stack transitions return a live observation of
    the host they actually produced. A separate stack history records the
    translated calls and their costs. -/
theorem StrictVectors.visit (v : StrictVectors host m live a) (tables : TableVectors v.strict t)
    (passes : ∀ {state xs}, live state xs → Passed m xs) (layout : ForwardLayout v.strict)
    (indices : IndexLive m live)
    (stack : QueryVector stacks.Pending host m live pending)
    (entries : QueryVector outcome.Entry host m live dense) (size : dense.val ≤ 32)
    (reads : QueryVector (alloc.vec.Vec outcome.Place) host m live s.row) (initial : M) :
    VisitSupply host m initial live
      (fun state stack xs => StackHistory host m initial true state stack xs ∧ live state xs) := by
  refine ⟨v.evalSupply tables passes layout indices stack entries size initial,?_⟩
  · intro state st xs h T item row
    cases item with
    | index =>
      exact v.heapStorage.words.retain (a.native.wordSize.trans (by decide)) v.width indices
        h.2 h.1.passed row
    | reads => exact reads.retain a.native.rowSize v.width indices h.2 h.1.passed row

noncomputable def StrictVectors.total (v : StrictVectors host m live a)
    (tables : TableVectors v.strict t)
    (passes : ∀ {state xs}, live state xs → Passed m xs) (layout : ForwardLayout v.strict)
    (indices : IndexLive m live)
    (stack : QueryVector stacks.Pending host m live pending)
    (entries : QueryVector outcome.Entry host m live dense) (size : dense.val ≤ 32)
    (reads : QueryVector (alloc.vec.Vec outcome.Place) host m live s.row) :
    Lemma.Machine.TotalStorage host m live s.word s.entry a.place := by
  refine ⟨⟨v.strict.merge,a.placeSize,v.places.slots⟩,v.strict,?_⟩
  intro initial prior here paid
  have ready : visitLive live prior initial [] := by simpa [visitLive] using here
  have valid : ∀ {state xs}, visitLive live prior state xs → Passed (m.after prior) xs :=
    fun active => paid.after_iff.mpr (passes active)
  have supply := (v.after prior).visit (tables.after prior) valid (layout.after prior)
    (indices.after prior) (stack.after prior) (entries.after prior) size (reads.after prior) initial
  exact ⟨_,_,supply,ready,fun h => h.2⟩

end Lemma.Ir.Execution
