module
public import Proofs.Steps.PureSources

/-! Reading the memo (`engine/src/core/eval/reads.rs`, `engine/src/core/eval/outcome.rs`): `get`,
`gather` and `force` against `Memo.ofEntries`, `Gets` and `Forces`. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow WP Lemma.Proofs

namespace Lemma.Link

open Lemma.Ir

open Classical in
theorem s1_ofEntries_cons (e : Entry) (es : List Entry) (π : Place) :
    Memo.ofEntries (e :: es) π = if e.place = π then some e.outcome else Memo.ofEntries es π := by
  unfold Memo.ofEntries
  by_cases h : e.place = π <;> simp [h]

theorem s1_ofEntries_nil (π : Place) : Memo.ofEntries [] π = none := by
  simp [Memo.ofEntries]

/-- `get`: the outcome of the entry of a place (`Lists.memo_get_spec`). -/
theorem s1_get_spec {nodes : List ir.program.Node} {heap : eval.heap.Heap}
    (hwf : WfHeap nodes heap) (hwe : WfExprs nodes) {memo : eval.outcome.Memo}
    {es : List Entry} (hm : Lists.MemoReads nodes heap memo es)
    {place : eval.outcome.Place} {π : Place} (hp : PlaceRep nodes heap place π) :
    eval.reads.get memo place ⦃ r =>
      OptOutcomeRep nodes heap r (Memo.ofEntries es π) ⦄ :=
  Lists.memo_get_spec hwf hwe hm.1 hm.2 hp

end Lemma.Link
