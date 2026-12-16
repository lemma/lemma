module
public import Proofs.Query.SearchRanges
public import Proofs.Machine.BytesApplication

/-! The cell ranges of intermediate search heaps, including thunk and argument builders. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Proofs Lemma.Bytes Lemma.Ir Lemma.Ir.Room
open Lemma.Machine Lemma.Machine.GlobalBytes

namespace Lemma.Link.QuerySearch

open HeapSpec

/-- The final cell count pays for every intermediate index along an actual sequence of writes. -/
structure RangeWrites (h hv : eval.heap.Heap) : Prop where
  length : h.cells.val.length ≤ hv.cells.val.length
  run : Replay.LightInv h → hv.cells.val.length < Usize.max →
    Replay.LightInv hv ∧ HeapExtends h hv ∧ NewRanges h hv

namespace RangeWrites

variable {h u hv : eval.heap.Heap}

theorem same (h : eval.heap.Heap) : RangeWrites h h :=
  ⟨le_rfl, fun inv _ => ⟨inv, heapExtends_refl _, .refl _⟩⟩

theorem intern {d i} (call : h.intern d = ok (i, hv)) (fit : DraftRanges d) :
    RangeWrites h hv := by
  refine ⟨Replay.intern_ok_len call, ?_⟩
  intro inv spare
  have made := Replay.intern_ok_light inv call spare
  exact ⟨Replay.lightInv_of_internLight made, made.1, .intern inv call spare fit⟩

theorem trans (first : RangeWrites h u) (last : RangeWrites u hv) : RangeWrites h hv := by
  refine ⟨first.length.trans last.length, ?_⟩
  intro inv spare
  obtain ⟨mid, a, ra⟩ := first.run inv (last.length.trans_lt spare)
  obtain ⟨done, b, rb⟩ := last.run mid spare
  exact ⟨done, heapExtends_trans a b, ra.trans rb b⟩

theorem preserve {nodes} (writes : RangeWrites h hv) (wf : WfHeap nodes h)
    (spare : hv.cells.val.length < Usize.max) (ranges : HeapRanges h) : HeapRanges hv := by
  obtain ⟨_, ext, delta⟩ := writes.run (Replay.lightInv_of_wf wf) spare
  exact ranges.extend ext delta

theorem history {S T : Type} {body : S → Result (ControlFlow S T)}
    {work : S → ControlFlow S T → Prop} {s t} (before : S → eval.heap.Heap)
    (after : T → eval.heap.Heap) (path : History body work s t)
    (one : ∀ z r, work z r → RangeWrites (before z)
      (match r with | .cont y => before y | .done y => after y)) :
    RangeWrites (before s) (after t) := by
  induction path with
  | stop _ step => exact one _ _ step
  | more _ step _ ih => exact (one _ _ step).trans ih

theorem builder {α : Type} {body : Builder α} {n width seed out} {write : BuilderWrite α}
    (path : BuilderPath body n width h seed out write)
    (one : ∀ h i x hv, write h i x hv → RangeWrites h hv) :
    RangeWrites h out.1 := by
  refine history Prod.fst Prod.fst path.1 ?_
  rintro ⟨heap, v, i⟩ r ⟨_, _, _, step⟩
  rcases r with ⟨heap', v', j⟩ | y
  · obtain ⟨x, _, wrote⟩ := step
    exact one _ _ _ _ wrote
  · subst y
    exact same _

theorem positions {path ps last} (writes : PositionWrites h path ps hv last) :
    RangeWrites h hv := by
  refine history Prod.fst Prod.fst writes ?_
  rintro ⟨heap, base, i⟩ r step
  rcases r with ⟨heap', id, j⟩ | y
  · obtain ⟨_, _, put⟩ := step
    exact intern put.1 trivial
  · subst y
    exact same _

theorem application {p f n args s} (trace : ApplicationRaw h p f n args s hv) :
    RangeWrites h hv := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, path, _, _, _, _, _, _,
    pushes, arguments, made, result, _⟩ := trace
  have batch := builder arguments (by
    rintro a i x b ⟨_, _, _, put⟩
    exact intern put.1 trivial)
  exact ((((intern path.1 trivial).trans (positions pushes)).trans batch).trans
    (intern made.1 trivial)).trans (intern result.1 trivial)

theorem element {v k t} (trace : ElementWrites h v k t hv) : RangeWrites h hv := by
  rcases trace.2 with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, inst, ready⟩
  · exact same _
  · exact (intern inst.1 trivial).trans (intern ready.1 trivial)

theorem frame {f op t j id} (trace : FrameWrite h f op t j id hv) : RangeWrites h hv := by
  obtain ⟨_, _, _, _, call⟩ := trace
  exact intern call.1 trivial

theorem thunks {body n ts write v}
    (path : ThunkPath body n h (u,ts) write)
    (one : ∀ h i x hv, write h i x hv → RangeWrites h hv)
    (call : DraftCall u (.List ts.deref) v hv)
    (cap : n * idBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  refine (builder path one).trans (intern call.1 ?_)
  have size : ts.val.length = n := by simpa using path.2.1
  simpa [DraftRanges, size] using cap

theorem literal {p es s} (trace : LiteralList h p es s hv)
    (cap : es.val.length * idBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  obtain ⟨_, _, _, path, call, _⟩ := trace
  refine thunks path ?_ call cap
  rintro a i x b ⟨_, _, put⟩
  exact intern put.1 trivial

theorem mapped {p e v n ts id} (path : ThunkPath (mappedBody p e v n) n.val h (u,ts) (MapWrites p e v))
    (call : DraftCall u (.List ts.deref) id hv)
    (cap : n.val * idBytes ≤ AddressWidth.w32.roomLimit) : RangeWrites h hv := by
  refine thunks path ?_ call cap
  rintro a i x b ⟨_, _, _, _, _, elt, _, ext, put⟩
  exact ((element elt).trans (frame ext)).trans (intern put.1 trivial)

end RangeWrites

end Lemma.Link.QuerySearch
