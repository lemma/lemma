module
public import Proofs.Machine.BytesProbe

/-! All pair comparisons on the current heap, including sort, membership
and key conflict checks. An empty range reads both endpoints before testing. -/

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow Lemma.Link Lemma.Link.HeapSpec Lemma.Proofs
open Lemma.eval.orders

namespace Lemma.Machine.GlobalBytes

def EmptyRead (h : eval.heap.Heap) (i : Usize) (b : Bool) :=
  empty_part h i = ok b ∧ ∃ ends, range_ends h i = ok ends ∧
  match ends with
  | none => b = false
  | some (lo,hi) => ∃ a c, ScalarRead h lo a ∧ ScalarRead h hi c ∧
      ∀ x y, a = some x → c = some y → ∃ o, ScalarOrder x y o

theorem emptyRead {h i b} (reads : MatchReads h) (call : empty_part h i = ok b) :
    EmptyRead h i b := by
  refine ⟨call,?_⟩
  unfold empty_part at call
  obtain ⟨ends,get,call⟩ := (bind_eq_ok ..).mp call
  refine ⟨ends,get,?_⟩
  cases ends with
  | none => exact (Result.ok_injective call).symm
  | some pair =>
    obtain ⟨lo,hi⟩ := pair
    obtain ⟨a,left,call⟩ := (bind_eq_ok ..).mp call
    obtain ⟨c,right,call⟩ := (bind_eq_ok ..).mp call
    have l := reads.1 _ _ left
    have r := reads.1 _ _ right
    refine ⟨a,c,l,r,?_⟩
    rintro x y rfl rfl
    obtain ⟨o,cmp,-⟩ := (bind_eq_ok ..).mp call
    exact ⟨o,reads.2.1 _ _ _ (l.2.1 _ rfl) (r.2.1 _ rfl) cmp⟩

def OrderReads (h : eval.heap.Heap) :=
  (∀ a b o, op_cmp h a b = ok o → ProbeOrder h a b o) ∧
  (∀ i b, empty_part h i = ok b → EmptyRead h i b) ∧ MatchReads h

theorem orderReads {nodes h} (wf : WfHeap nodes h) (small : CellsSmall h) : OrderReads h := by
  have reads := matchReads wf small
  exact ⟨fun _ _ _ => probeOrder wf reads,fun _ _ => emptyRead reads,reads⟩

end Lemma.Machine.GlobalBytes
