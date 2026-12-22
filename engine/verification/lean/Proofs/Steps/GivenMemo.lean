module
public import Proofs.Steps.GivenSpecs
public import Proofs.Steps.GivenContext
public import Proofs.CommonRust

/-! The base of the proofs of the `given` family: the memo, `force` and the heap
functions on cells. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir Classical

/-- `get`: the outcome of a place in the memo. -/
theorem gv_get {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} {p : eval.outcome.Place} {π : Place}
    (hw : WfHeap nodes heap) (hwe : WfExprs nodes) (hm : MemoEntriesRep nodes heap memo es)
    (hd : (es.map (·.place)).Nodup) (hp : PlaceRep nodes heap p π) :
    eval.reads.get memo p ⦃ r =>
      match r with
      | none => Memo.ofEntries es π = none
      | some o => ∃ o', OutcomeRep nodes heap o o' ∧ Memo.ofEntries es π = some o' ⦄ := by
  refine spec_mono (Lists.memo_get_spec hw hwe hm hd hp) ?_
  intro r hr
  cases r <;> cases h : Memo.ofEntries es π <;> simp_all [OptOutcomeRep]

/-- What `force` of the thunk `T` gives: the places read and the outcome that `Forces` says, or the
place of the expression that the memo has no outcome of. -/
def GvForced (nodes : List ir.program.Node) (heap : eval.heap.Heap) (es : List Entry)
    (T : Ir.Thunk) : eval.reads.Forced → Prop
  | .Got rs o => ∃ rs' o', DoneRep nodes heap rs o rs' o' ∧ Forces (Memo.ofEntries es) T rs' o'
  | .Need q => ∃ (e : Expr) (Φ : Frame) (πq : Place), T = .pending e Φ ∧
      PlaceRep nodes heap q πq ∧ πq = ⟨Φ, e⟩ ∧ Memo.ofEntries es πq = none

/-- `force` of a thunk. -/
theorem gv_force {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    {memo : eval.outcome.Memo} {es : List Entry} {t : Usize} {T : Ir.Thunk}
    (hw : WfHeap nodes heap) (hwe : WfExprs nodes) (hm : MemoEntriesRep nodes heap memo es)
    (hd : (es.map (·.place)).Nodup) (hT : ThunkRep nodes heap t.val T) :
    eval.reads.force heap memo t ⦃ r => GvForced nodes heap es T r ⦄ := by
  unfold eval.reads.force eval.reads.thunk_read
  cases hT with
  | @ready i v x h hv =>
    have hc : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell)
        heap.cells t = ok (eval.heap.Cell.Ready v) := by
      simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]
    rw [hc]
    simp only [bind_ok, spec_ok]
    refine ⟨[], .val x, ⟨.nil, .val hv⟩, .ready⟩
  | @pending i e f x Φ h he hf =>
    have hc : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice eval.heap.Cell)
        heap.cells t = ok (eval.heap.Cell.Pending e f) := by
      simp [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_usize, h]
    rw [hc]
    simp only [bind_ok]
    have hp : PlaceRep nodes heap ({ frame := f, expr := e } : eval.outcome.Place) ⟨Φ, x⟩ :=
      ⟨hf, he⟩
    have hg := gv_get hw hwe hm hd hp
    step with hg as ⟨o, ho⟩
    cases o with
    | none =>
      simp only [spec_ok]
      exact ⟨x, Φ, ⟨Φ, x⟩, rfl, hp, rfl, ho⟩
    | some o1 =>
      obtain ⟨o', hor, hmo⟩ := ho
      step with s1_one_place as ⟨v, hv⟩
      refine ⟨[⟨Φ, x⟩], o', ⟨?_, hor⟩, .pending hmo⟩
      rw [hv]
      exact .cons hp .nil

end Lemma.Link
